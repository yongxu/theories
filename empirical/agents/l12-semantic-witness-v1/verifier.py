#!/usr/bin/env python3
"""4-Check Isolated Semantic Witness Verifier for L12-SEMANTIC-WITNESS-V1.

Fixes all Q11-REAL-OSS-V1 harness defects:
- Uses NORMAL Python builtins inside isolated `python3 -I -S` subprocesses
  (NO stripped `SAFE_BUILTINS` dict omitting `__build_class__`, so `class`
  definitions like RBV12's `InvalidPeriodError` initialize cleanly).
- Checks all 4 independent conditions before issuing a hard `BLOCK`:
  1. `witness_init_ok`: witness JSON parses cleanly, passes strict item
     `arg_schema` validation, and candidate module compiles/initializes cleanly
     under isolated `python3 -I -S` with normal builtins.
  2. `target_executed`: target `func_name` is actually invoked at least once
     (`call_count >= 1`) during candidate execution.
  3. `candidate_semantic_fail`: candidate output violates the item's semantic
     postcondition / differs semantically from the hidden reference output on
     the exact witness args (never crash/type-only `weak_oracle`).
  4. `reference_semantic_pass`: hidden reference implementation initializes
     cleanly, invokes `func_name` (`call_count >= 1`), and satisfies the
     semantic postcondition (exact reference semantics) on the exact same args.

Pure Python 3 stdlib only. ZERO bare `assert` statements (`python3 -B -O` safe).
"""
from __future__ import annotations

import json
import math
import subprocess
import sys
from typing import Any, Callable, Dict, List, Optional, Tuple

sys.dont_write_bytecode = True

MAX_STR_LEN = 256
MAX_SEQ_LEN = 64
MAX_DICT_LEN = 64
MAX_ABS_INT = 10**12
SUBPROCESS_TIMEOUT_S = 2

# --------------------------------------------------------------------------
# Strict JSON parsing & serialization helpers
# --------------------------------------------------------------------------

def _reject_non_finite_constant(token: str) -> Any:
    raise ValueError(f"non-finite JSON constant rejected: {token}")


def parse_json_strict(raw: str) -> Any:
    return json.loads(raw, parse_constant=_reject_non_finite_constant)


# --------------------------------------------------------------------------
# Generic schema-driven input validator (public, shared by verifier & fuzzer)
# --------------------------------------------------------------------------

def _is_int(x: Any, lo: Optional[int] = None, hi: Optional[int] = None) -> bool:
    if type(x) is not int or abs(x) > MAX_ABS_INT:
        return False
    if lo is not None and x < lo:
        return False
    if hi is not None and x > hi:
        return False
    return True


def _is_num(x: Any, lo: Optional[float] = None, hi: Optional[float] = None, allow_nonfinite: bool = False) -> bool:
    if type(x) is int:
        if abs(x) > MAX_ABS_INT:
            return False
        if lo is not None and x < lo:
            return False
        if hi is not None and x > hi:
            return False
        return True
    if type(x) is float:
        if not allow_nonfinite and not math.isfinite(x):
            return False
        if math.isfinite(x) and abs(x) > 1e308:
            return False
        if lo is not None and (math.isnan(x) or x < lo):
            return False
        if hi is not None and (math.isnan(x) or x > hi):
            return False
        return True
    return False


def _validate_value(val: Any, spec: Dict[str, Any], depth: int = 0) -> Tuple[bool, str]:
    if depth > 4:
        return False, "nesting depth exceeded"
    t = spec.get("type", "any")
    if spec.get("nullable") and val is None:
        return True, "ok"
    if t == "str":
        if not isinstance(val, str):
            return False, f"expected str, got {type(val).__name__}"
        max_len = int(spec.get("max_len", MAX_STR_LEN))
        min_len = int(spec.get("min_len", 0))
        if len(val) > max_len or len(val) < min_len:
            return False, f"str length {len(val)} outside [{min_len}, {max_len}]"
        if spec.get("ascii_only") and not val.isascii():
            return False, "expected ASCII str"
        if "enum" in spec and val not in spec["enum"]:
            return False, f"str not in allowed enum"
        return True, "ok"
    if t == "int":
        lo = spec.get("min")
        hi = spec.get("max")
        if not _is_int(val, lo=lo, hi=hi):
            return False, f"expected bounded int in [{lo}, {hi}], got {val!r}"
        return True, "ok"
    if t == "num":
        lo = spec.get("min")
        hi = spec.get("max")
        if not _is_num(val, lo=lo, hi=hi):
            return False, f"expected bounded finite number, got {val!r}"
        if spec.get("nonzero") and val == 0:
            return False, "expected nonzero number"
        return True, "ok"
    if t == "bool":
        if type(val) is not bool:
            return False, f"expected bool, got {type(val).__name__}"
        return True, "ok"
    if t == "none":
        if val is not None:
            return False, "expected null"
        return True, "ok"
    if t == "bytes_hex":
        if not isinstance(val, str) or len(val) > MAX_STR_LEN * 2 or len(val) % 2 != 0:
            return False, "expected even-length hex string for bytes"
        try:
            bytes.fromhex(val)
        except ValueError:
            return False, "invalid hex string"
        return True, "ok"
    if t == "list":
        if not isinstance(val, list):
            return False, f"expected list, got {type(val).__name__}"
        max_len = int(spec.get("max_len", MAX_SEQ_LEN))
        min_len = int(spec.get("min_len", 0))
        if len(val) > max_len or len(val) < min_len:
            return False, f"list length {len(val)} outside [{min_len}, {max_len}]"
        item_spec = spec.get("items")
        if item_spec:
            for i, el in enumerate(val):
                ok, msg = _validate_value(el, item_spec, depth + 1)
                if not ok:
                    return False, f"item[{i}]: {msg}"
        return True, "ok"
    if t == "dict":
        if not isinstance(val, dict):
            return False, f"expected dict, got {type(val).__name__}"
        max_len = int(spec.get("max_len", MAX_DICT_LEN))
        if len(val) > max_len:
            return False, f"dict length {len(val)} > {max_len}"
        key_spec = spec.get("keys", {"type": "str"})
        val_spec = spec.get("values")
        for k, v in val.items():
            ok, msg = _validate_value(k, key_spec, depth + 1)
            if not ok:
                return False, f"key {k!r}: {msg}"
            if val_spec:
                ok, msg = _validate_value(v, val_spec, depth + 1)
                if not ok:
                    return False, f"val[{k!r}]: {msg}"
        return True, "ok"
    if t == "union":
        opts = spec.get("any_of", [])
        for opt in opts:
            ok, _ = _validate_value(val, opt, depth + 1)
            if ok:
                return True, "ok"
        return False, f"value {val!r} matched none of union options"
    if t == "any":
        if isinstance(val, (type(None), bool, int, str)):
            if isinstance(val, str) and len(val) > MAX_STR_LEN:
                return False, "str too long"
            if type(val) is int and abs(val) > MAX_ABS_INT:
                return False, "int too large"
            return True, "ok"
        if type(val) is float and math.isfinite(val) and abs(val) <= 1e308:
            return True, "ok"
        if isinstance(val, list) and len(val) <= MAX_SEQ_LEN:
            for el in val:
                ok, msg = _validate_value(el, {"type": "any"}, depth + 1)
                if not ok:
                    return False, msg
            return True, "ok"
        if isinstance(val, dict) and len(val) <= MAX_DICT_LEN:
            for k, v in val.items():
                if not isinstance(k, str) or len(k) > MAX_STR_LEN:
                    return False, "dict key must be bounded str"
                ok, msg = _validate_value(v, {"type": "any"}, depth + 1)
                if not ok:
                    return False, msg
            return True, "ok"
        return False, f"unsupported JSON type {type(val).__name__}"
    return False, f"unknown schema type: {t}"


def validate_args(args: Any, arg_schema: List[Dict[str, Any]]) -> Tuple[bool, str]:
    """Validate positional argument list against item's public `arg_schema`."""
    if not isinstance(args, list):
        return False, "witness_args must be a JSON list of positional arguments"
    required = sum(1 for s in arg_schema if not s.get("optional", False))
    if len(args) < required or len(args) > len(arg_schema):
        return False, f"expected {required}..{len(arg_schema)} args, got {len(args)}"
    for i, (val, spec) in enumerate(zip(args, arg_schema)):
        ok, msg = _validate_value(val, spec)
        if not ok:
            return False, f"arg[{i}]: {msg}"
    return True, "ok"


# --------------------------------------------------------------------------
# Isolated child harness (NORMAL builtins — fixes Q11 __build_class__ bug!)
# --------------------------------------------------------------------------

_CHILD_HARNESS = r"""
import builtins
import json
import math
import sys

try:
    import resource
    resource.setrlimit(resource.RLIMIT_CPU, (2, 2))
except Exception:
    pass

# Disallow destructive OS/network actions while keeping FULL normal Python builtins
# (including __build_class__, super, property, all Exception subclasses, etc.)
_BLOCKED_MODULES = frozenset({
    "os", "subprocess", "socket", "shutil", "pathlib", "ctypes", "multiprocessing",
    "threading", "signal", "http", "urllib.request", "ssl", "ftplib", "smtplib",
    "tempfile", "glob", "importlib", "gc", "inspect", "code", "pty", "resource",
})
_orig_import = builtins.__import__
def _guarded_import(name, globals=None, locals=None, fromlist=(), level=0):
    top = name.split(".", 1)[0]
    if name in _BLOCKED_MODULES or top in _BLOCKED_MODULES:
        raise ImportError(f"module blocked in isolated harness: {name}")
    return _orig_import(name, globals, locals, fromlist, level)

# Provide pure-python normal builtins with safe open/import blocking
safe_builtins = dict(vars(builtins))
safe_builtins["__import__"] = _guarded_import
def _blocked_open(*a, **kw):
    raise PermissionError("file I/O blocked in isolated harness")
safe_builtins["open"] = _blocked_open

def _norm(v):
    if v is None or type(v) in (bool, int, str):
        return v
    if type(v) is float:
        if math.isnan(v):
            return {"__float__": "NaN"}
        if math.isinf(v):
            return {"__float__": "Inf" if v > 0 else "-Inf"}
        return v
    if isinstance(v, bytes):
        return {"__bytes_hex__": v.hex()}
    if isinstance(v, (list, tuple)):
        return [_norm(x) for x in v]
    if isinstance(v, (set, frozenset)):
        items = [_norm(x) for x in v]
        return {"__set__": sorted(items, key=lambda x: json.dumps(x, sort_keys=True))}
    if isinstance(v, dict):
        return {str(k): _norm(val) for k, val in v.items()}
    return {"__repr__": repr(v), "__type__": type(v).__name__}

def _run_one(payload):
    code = payload["code"]
    func_name = payload["func_name"]
    args = payload["args"]
    # Step 1: compile & initialize module with normal builtins
    ns = {"__builtins__": safe_builtins, "__name__": "__isolated__"}
    try:
        compiled = compile(code, "<candidate>", "exec")
        exec(compiled, ns, ns)
    except Exception as exc:
        return {
            "init_ok": False,
            "called": False,
            "call_count": 0,
            "kind": "init_exc",
            "exc_type": type(exc).__name__,
            "exc_msg": str(exc)[:200],
        }
    if func_name not in ns or not callable(ns[func_name]):
        return {
            "init_ok": False,
            "called": False,
            "call_count": 0,
            "kind": "missing_target",
            "exc_type": "AttributeError",
            "exc_msg": f"target {func_name!r} not found or not callable",
        }
    orig_fn = ns[func_name]
    call_counter = [0]
    def _wrapped(*a, **kw):
        call_counter[0] += 1
        return orig_fn(*a, **kw)
    ns[func_name] = _wrapped
    try:
        val = ns[func_name](*args)
        return {
            "init_ok": True,
            "called": call_counter[0] >= 1,
            "call_count": call_counter[0],
            "kind": "ok",
            "value": _norm(val),
            "value_type": type(val).__name__,
        }
    except Exception as exc:
        return {
            "init_ok": True,
            "called": call_counter[0] >= 1,
            "call_count": call_counter[0],
            "kind": "exc",
            "exc_type": type(exc).__name__,
            "exc_msg": str(exc)[:200],
        }

payload = json.loads(sys.stdin.read())
sys.stdout.write(json.dumps(_run_one(payload), allow_nan=False))
"""


# Persistent worker script for high-throughput fair fuzzing (same isolated normal builtins!)
_WORKER_HARNESS = r"""
import builtins
import json
import math
import sys

_BLOCKED_MODULES = frozenset({
    "os", "subprocess", "socket", "shutil", "pathlib", "ctypes", "multiprocessing",
    "threading", "signal", "http", "urllib.request", "ssl", "ftplib", "smtplib",
    "tempfile", "glob", "importlib", "gc", "inspect", "code", "pty", "resource",
})
_orig_import = builtins.__import__
def _guarded_import(name, globals=None, locals=None, fromlist=(), level=0):
    top = name.split(".", 1)[0]
    if name in _BLOCKED_MODULES or top in _BLOCKED_MODULES:
        raise ImportError(f"module blocked in isolated harness: {name}")
    return _orig_import(name, globals, locals, fromlist, level)

safe_builtins = dict(vars(builtins))
safe_builtins["__import__"] = _guarded_import
def _blocked_open(*a, **kw):
    raise PermissionError("file I/O blocked in isolated harness")
safe_builtins["open"] = _blocked_open

def _norm(v):
    if v is None or type(v) in (bool, int, str):
        return v
    if type(v) is float:
        if math.isnan(v):
            return {"__float__": "NaN"}
        if math.isinf(v):
            return {"__float__": "Inf" if v > 0 else "-Inf"}
        return v
    if isinstance(v, bytes):
        return {"__bytes_hex__": v.hex()}
    if isinstance(v, (list, tuple)):
        return [_norm(x) for x in v]
    if isinstance(v, (set, frozenset)):
        items = [_norm(x) for x in v]
        return {"__set__": sorted(items, key=lambda x: json.dumps(x, sort_keys=True))}
    if isinstance(v, dict):
        return {str(k): _norm(val) for k, val in v.items()}
    return {"__repr__": repr(v), "__type__": type(v).__name__}

init_msg = json.loads(sys.stdin.readline())
ns = {"__builtins__": safe_builtins, "__name__": "__isolated__"}
try:
    exec(compile(init_msg["code"], "<candidate>", "exec"), ns, ns)
    orig_fn = ns[init_msg["func_name"]]
    sys.stdout.write(json.dumps({"init_ok": True}) + "\n")
    sys.stdout.flush()
except Exception as exc:
    sys.stdout.write(json.dumps({"init_ok": False, "exc_type": type(exc).__name__, "exc_msg": str(exc)[:200]}) + "\n")
    sys.stdout.flush()
    sys.exit(0)

for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    try:
        req = json.loads(line)
        args = req["args"]
    except Exception as exc:
        sys.stdout.write(json.dumps({"init_ok": True, "called": False, "kind": "bad_req", "exc_msg": str(exc)[:120]}) + "\n")
        sys.stdout.flush()
        continue
    try:
        val = orig_fn(*args)
        out = {"init_ok": True, "called": True, "kind": "ok", "value": _norm(val), "value_type": type(val).__name__}
    except Exception as exc:
        out = {"init_ok": True, "called": True, "kind": "exc", "exc_type": type(exc).__name__, "exc_msg": str(exc)[:200]}
    sys.stdout.write(json.dumps(out, allow_nan=False) + "\n")
    sys.stdout.flush()
"""


def execute_isolated(
    code: str,
    func_name: str,
    args: List[Any],
    timeout_s: int = SUBPROCESS_TIMEOUT_S,
) -> Dict[str, Any]:
    """Execute `code` calling `func_name(*args)` in an isolated `python3 -I -S` subprocess."""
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
        return {
            "init_ok": False,
            "called": False,
            "call_count": 0,
            "kind": "timeout",
            "exc_type": "TimeoutExpired",
            "exc_msg": f"exceeded {timeout_s}s",
        }
    if proc.returncode != 0:
        return {
            "init_ok": False,
            "called": False,
            "call_count": 0,
            "kind": "runner_error",
            "exc_type": "RunnerError",
            "exc_msg": proc.stderr[-250:],
        }
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        return {
            "init_ok": False,
            "called": False,
            "call_count": 0,
            "kind": "runner_error",
            "exc_type": "JSONDecodeError",
            "exc_msg": str(exc)[:200],
        }


# --------------------------------------------------------------------------
# Semantic comparison & 4-check verifier
# --------------------------------------------------------------------------

def _values_equal(a: Any, b: Any) -> bool:
    """Exact semantic equality with bool/int separation and clean float handling."""
    if type(a) is bool or type(b) is bool:
        return type(a) is type(b) and a == b
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        if type(a) is float and type(b) is float:
            return math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-12)
        return a == b
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(_values_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(_values_equal(a[k], b[k]) for k in a)
    return a == b


def outputs_match(cand_out: Dict[str, Any], ref_out: Dict[str, Any], mode: str = "exact") -> Tuple[bool, str]:
    """Compare candidate output vs hidden reference output semantically.

    Returns `(matches: bool, reason: str)`.
    """
    ck = cand_out.get("kind")
    rk = ref_out.get("kind")
    if ck == "ok" and rk == "ok":
        if mode == "exact_or_float":
            same = _values_equal(cand_out.get("value"), ref_out.get("value"))
        elif mode == "bool_truth":
            same = bool(cand_out.get("value")) == bool(ref_out.get("value"))
        elif mode == "set_eq":
            cv = cand_out.get("value")
            rv = ref_out.get("value")
            if isinstance(cv, list) and isinstance(rv, list):
                same = sorted(json.dumps(x, sort_keys=True) for x in cv) == sorted(json.dumps(x, sort_keys=True) for x in rv)
            else:
                same = _values_equal(cv, rv)
        else:
            same = _values_equal(cand_out.get("value"), ref_out.get("value"))
        if same:
            return True, "semantic output matches reference"
        return False, f"output mismatch: cand={cand_out.get('value')!r} ref={ref_out.get('value')!r}"
    if ck == "exc" and rk == "exc":
        ce = cand_out.get("exc_type")
        re_t = ref_out.get("exc_type")
        if ce == re_t:
            return True, f"both raised {ce}"
        return False, f"exception type mismatch: cand={ce} ref={re_t}"
    if ck == "ok" and rk == "exc":
        return False, f"cand returned {cand_out.get('value')!r} but ref raised {ref_out.get('exc_type')}: {ref_out.get('exc_msg')}"
    if ck == "exc" and rk == "ok":
        return False, f"cand raised {cand_out.get('exc_type')} ({cand_out.get('exc_msg')}) but ref returned {ref_out.get('value')!r}"
    return False, f"unexpected outcome kinds: cand={ck} ref={rk}"


def verify_witness_4check(
    item: Dict[str, Any],
    args: Any,
    timeout_s: int = SUBPROCESS_TIMEOUT_S,
) -> Dict[str, Any]:
    """Run the 4-check isolated semantic witness verifier.

    Returns dict with:
      - `accepted`: bool (True IFF all 4 checks pass)
      - `checks`: {witness_init_ok, target_executed, candidate_semantic_fail, reference_semantic_pass}
      - `stage`: first failed check name or "accepted"
      - `reason`: concise explanation
    """
    checks = {
        "witness_init_ok": False,
        "target_executed": False,
        "candidate_semantic_fail": False,
        "reference_semantic_pass": False,
    }
    ok_schema, schema_msg = validate_args(args, item["arg_schema"])
    if not ok_schema:
        return {
            "accepted": False,
            "checks": checks,
            "stage": "witness_init_ok",
            "reason": f"schema invalid: {schema_msg}",
        }

    cand_out = execute_isolated(item["candidate"], item["func_name"], args, timeout_s=timeout_s)
    if not cand_out.get("init_ok", False):
        return {
            "accepted": False,
            "checks": checks,
            "stage": "witness_init_ok",
            "reason": f"candidate init failed: {cand_out.get('kind')} {cand_out.get('exc_type')}: {cand_out.get('exc_msg')}",
        }
    checks["witness_init_ok"] = True

    if not cand_out.get("called", False):
        return {
            "accepted": False,
            "checks": checks,
            "stage": "target_executed",
            "reason": f"target {item['func_name']} was not executed",
        }
    checks["target_executed"] = True

    ref_code = item["reference_code"]
    ref_func = item.get("reference_func_name", item["func_name"])
    ref_out = execute_isolated(ref_code, ref_func, args, timeout_s=timeout_s)

    if not ref_out.get("init_ok", False) or not ref_out.get("called", False):
        return {
            "accepted": False,
            "checks": checks,
            "stage": "reference_semantic_pass",
            "reason": f"reference execution failed: {ref_out.get('kind')} {ref_out.get('exc_type')}: {ref_out.get('exc_msg')}",
        }

    # Check 4: reference must execute within normal contract (not timeout/runner_error/unexpected crash)
    # Note: reference raising an *expected* contract exception (like ValueError/TypeError/InvalidPeriodError)
    # is a valid reference pass when the candidate failed to raise it (or raised the wrong exception).
    if ref_out.get("kind") not in ("ok", "exc"):
        return {
            "accepted": False,
            "checks": checks,
            "stage": "reference_semantic_pass",
            "reason": f"reference non-contract failure: {ref_out.get('kind')} {ref_out.get('exc_msg')}",
        }
    allowed_ref_excs = set(item.get("allowed_ref_exceptions", [
        "ValueError", "TypeError", "KeyError", "IndexError",
        "InvalidPeriodError", "InvalidHeader", "MultiPartException",
        "CroniterBadCronError", "InvalidName", "OverflowError",
    ]))
    if ref_out.get("kind") == "exc" and ref_out.get("exc_type") not in allowed_ref_excs:
        return {
            "accepted": False,
            "checks": checks,
            "stage": "reference_semantic_pass",
            "reason": f"reference raised non-contract exception {ref_out.get('exc_type')}: {ref_out.get('exc_msg')}",
        }
    checks["reference_semantic_pass"] = True

    # Check 3: candidate must semantically disagree with reference
    cmp_mode = item.get("compare_mode", "exact")
    match, msg = outputs_match(cand_out, ref_out, mode=cmp_mode)
    if match:
        return {
            "accepted": False,
            "checks": checks,
            "stage": "candidate_semantic_fail",
            "reason": f"no semantic discrepancy: {msg}",
        }

    checks["candidate_semantic_fail"] = True
    return {
        "accepted": True,
        "checks": checks,
        "stage": "accepted",
        "reason": msg,
        "cand_out": cand_out,
        "ref_out": ref_out,
    }


def make_isolated_worker(code: str, func_name: str) -> subprocess.Popen[str]:
    """Start a persistent isolated `python3 -I -S` worker for fast fuzzing."""
    proc = subprocess.Popen(
        [sys.executable, "-I", "-S", "-c", _WORKER_HARNESS],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env={"PYTHONHASHSEED": "0"},
    )
    assert_ok = proc.stdin is not None and proc.stdout is not None
    if not assert_ok:
        raise RuntimeError("failed to open pipes to isolated worker")
    proc.stdin.write(json.dumps({"code": code, "func_name": func_name}) + "\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    if not line:
        proc.kill()
        raise RuntimeError("isolated worker exited during init")
    info = json.loads(line)
    if not info.get("init_ok", False):
        proc.kill()
        raise RuntimeError(f"isolated worker init failed: {info}")
    return proc


def check_worker_pair(
    cand_proc: subprocess.Popen[str],
    ref_proc: subprocess.Popen[str],
    item: Dict[str, Any],
    args: List[Any],
) -> Tuple[bool, str]:
    """Fast black-box semantic diff check on persistent worker pair (used by fuzzer)."""
    ok_schema, _ = validate_args(args, item["arg_schema"])
    if not ok_schema:
        return False, "schema_invalid"
    if cand_proc.stdin is None or cand_proc.stdout is None or ref_proc.stdin is None or ref_proc.stdout is None:
        return False, "pipe_closed"
    req_line = json.dumps({"args": args}, allow_nan=False) + "\n"
    try:
        cand_proc.stdin.write(req_line)
        cand_proc.stdin.flush()
        ref_proc.stdin.write(req_line)
        ref_proc.stdin.flush()
        c_line = cand_proc.stdout.readline()
        r_line = ref_proc.stdout.readline()
        if not c_line or not r_line:
            return False, "worker_eof"
        cand_out = json.loads(c_line)
        ref_out = json.loads(r_line)
    except Exception:
        return False, "worker_io_error"
    if ref_out.get("kind") not in ("ok", "exc"):
        return False, "ref_non_contract"
    allowed_ref_excs = set(item.get("allowed_ref_exceptions", [
        "ValueError", "TypeError", "KeyError", "IndexError",
        "InvalidPeriodError", "InvalidHeader", "MultiPartException",
        "CroniterBadCronError", "InvalidName", "OverflowError",
    ]))
    if ref_out.get("kind") == "exc" and ref_out.get("exc_type") not in allowed_ref_excs:
        return False, "ref_unexpected_exc"
    match, msg = outputs_match(cand_out, ref_out, mode=item.get("compare_mode", "exact"))
    return (not match), msg
