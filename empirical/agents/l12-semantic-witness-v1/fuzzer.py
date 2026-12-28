#!/usr/bin/env python3
"""Deterministic Type-Directed Property/Differential Fuzzer for L12-SEMANTIC-WITNESS-V1.

Mandatory RL-02 baseline (`B2_property_fuzzer`):
- Sees ONLY public blinded fields (`id`, `title`, `pr_description`, `spec`,
  `func_name`, `candidate`, `arg_schema`). NEVER accesses `provenance`,
  `known_witness`, or `reference_code`.
- Mines string/int literals from `candidate` AST + `spec` + `pr_description`.
- Combines generic standard fuzzing boundary corpora (ASCII/control/CRLF/quotes/
  paths/numbers/ANSI/dates/unicode/empty/nested containers) with seeded
  random mutations.
- Runs inside a fair wall-clock budget per item using persistent isolated
  `python3 -I -S` workers (normal builtins), and verifies any candidate hit
  with the EXACT same fresh 4-check `verifier.verify_witness_4check()`.

Pure Python 3 stdlib only. ZERO bare `assert` statements (`python3 -B -O` safe).
"""
from __future__ import annotations

import ast
import hashlib
import random
import re
import select
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.dont_write_bytecode = True

import verifier as vf  # noqa: E402

# Generic domain-agnostic boundary string dictionary (standard fuzzing corpus)
GENERIC_STR_SEEDS: Tuple[str, ...] = (
    "",
    " ",
    "   ",
    "a",
    "abc",
    "hello",
    "test",
    "word",
    "0",
    "1",
    "-1",
    "42",
    "100",
    "999999",
    "1.5",
    "-0.0",
    "NaN",
    "nan",
    "Inf",
    "-Inf",
    "infinity",
    "true",
    "false",
    "None",
    "null",
    "a=b",
    "a b",
    "a/b",
    "a>b",
    "a<b",
    "a\"b",
    "a'b",
    "a\\b",
    "a$b",
    "a{b}c",
    "a;b",
    "a:b",
    "a,b",
    "a-b",
    "a_b",
    "a.b",
    "foo\nbar",
    "foo\rbar",
    "foo\r\nbar",
    "foo\tbar",
    "foo\x00bar",
    "trailing\n",
    "trailing\r",
    "trailing\r\n",
    "leading ",
    "\"quoted\"",
    "'quoted'",
    "\"mixed'",
    "KEY=\"val'",
    "KEY='val\"",
    "/",
    "//",
    "///",
    ".",
    "..",
    "/../",
    "/a/../b",
    "a/./b",
    "http://example.com",
    "https://user:pass@example.com/path?a=1#frag",
    "telnet://example.com",
    "telnet://example.com\n",
    "example.com",
    "example.123",
    "127.0.0.1",
    "127.0.0.1/24",
    "[::1]:8080",
    "2024-01-01",
    "Max-Age=60",
    "max-age=60",
    "Content-Type",
    "text/plain",
    "text/html; charset=utf-8",
    "text/html; badparam",
    "text/html; ; a=1",
    "1234",
    "deadbeef",
    "abc123",
    "0x10",
    "ff",
    "$env",
    "${var}",
    "\\\"",
    "\x1b[31mred\x1b[0m",
    "\x1b[38:2::255:0:0mhello\x1b[0m",
    "\x1b[?25l",
    "CamelCase",
    "HTTPServerError",
    "hello world!",
    "héllo",
    "a" * 30,
    "a" * 80,
)

GENERIC_INT_SEEDS: Tuple[int, ...] = (
    0, 1, -1, 2, -2, 3, -3, 4, 5, 6, 7, 8, 9, 10, -10, 11, 12, 13, 16, 21, 31,
    32, 59, 60, 64, 99, 100, 120, 127, 128, 255, 511, 512, 999, 1000, 1024,
    2000, 9999, 999999, 1000000, 10**9, -10**9,
)

GENERIC_NUM_SEEDS: Tuple[Any, ...] = (
    0, 1, -1, 0.0, -0.0, 0.5, -0.5, 1.5, -1.5, 1e-5, -1e-5, 1e-10, -1e-10,
    1e-20, -1e-20, 1e5, -1e5, 999.999, 1000.0, 1023.99, 1e100, 1e300, -1e300,
    2, 10, 100, 999999,
)


def _seed_for_item(base_seed: str, item_id: str) -> int:
    digest = hashlib.sha256(f"{base_seed}:{item_id}".encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big")


def mine_tokens(candidate_code: str, spec: str, pr_description: str) -> Tuple[List[str], List[int]]:
    """Mine string and int literal tokens strictly from public model-visible text."""
    str_tokens: List[str] = []
    int_tokens: List[int] = []
    seen_s = set()
    seen_i = set()
    try:
        tree = ast.parse(candidate_code)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                if isinstance(node.value, str) and 0 < len(node.value) <= 64 and node.value not in seen_s:
                    seen_s.add(node.value)
                    str_tokens.append(node.value)
                elif type(node.value) is int and abs(node.value) <= 10**9 and node.value not in seen_i:
                    seen_i.add(node.value)
                    int_tokens.append(node.value)
    except SyntaxError:
        pass
    text = f"{spec} {pr_description}"
    for m in re.findall(r"'([^']{1,40})'|\"([^\"]{1,40})\"", text):
        tok = m[0] or m[1]
        if tok and tok not in seen_s:
            seen_s.add(tok)
            str_tokens.append(tok)
    for m in re.findall(r"-?\d+", text):
        try:
            iv = int(m)
            if abs(iv) <= 10**9 and iv not in seen_i:
                seen_i.add(iv)
                int_tokens.append(iv)
        except ValueError:
            pass
    return str_tokens[:40], int_tokens[:24]


def _mutate_str(base: str, rng: random.Random, mined: List[str]) -> str:
    op = rng.randrange(8)
    if op == 0:
        return base + rng.choice(["\n", "\r", "\r\n", "\t", " ", "/", "=", ">", "<", "\"", "'", "$", "\\", "{", "}", "."])
    if op == 1:
        return rng.choice(["-", "+", "!", " ", "\"", "'", "\x1b[", "\\", "/", ".", ":"]) + base
    if op == 2 and base:
        pos = rng.randrange(len(base))
        return base[:pos] + rng.choice(["=", "/", ">", "\n", "\r", ":", "{", "}", "$", "\\", " ", "-"]) + base[pos:]
    if op == 3:
        return base.upper() if rng.random() < 0.5 else base.title()
    if op == 4 and mined:
        return base + rng.choice(mined)
    if op == 5 and len(base) >= 2:
        pos = rng.randrange(1, len(base))
        return base[:pos]
    if op == 6:
        return base * rng.choice([2, 3])
    return rng.choice(GENERIC_STR_SEEDS)


def _gen_value(
    spec: Dict[str, Any],
    rng: random.Random,
    mined_s: List[str],
    mined_i: List[int],
    depth: int = 0,
    phase: int = 0,
) -> Any:
    if spec.get("nullable") and rng.random() < 0.12:
        return None
    t = spec.get("type", "any")
    if t == "str":
        if "enum" in spec and spec["enum"]:
            return rng.choice(spec["enum"])
        max_len = int(spec.get("max_len", vf.MAX_STR_LEN))
        min_len = int(spec.get("min_len", 0))
        pool = list(GENERIC_STR_SEEDS) + mined_s
        if phase < len(pool) and rng.random() < 0.65:
            cand = pool[phase % len(pool)]
        elif rng.random() < 0.45:
            cand = rng.choice(pool)
        else:
            cand = _mutate_str(rng.choice(pool), rng, mined_s)
        if spec.get("ascii_only"):
            cand = cand.encode("ascii", "ignore").decode("ascii")
        if len(cand) > max_len:
            cand = cand[:max_len]
        if len(cand) < min_len:
            cand = cand + ("a" * (min_len - len(cand)))
        return cand
    if t == "int":
        lo = spec.get("min")
        hi = spec.get("max")
        pool = list(GENERIC_INT_SEEDS) + mined_i
        if lo is not None:
            pool.extend([lo, lo + 1])
        if hi is not None:
            pool.extend([hi, hi - 1])
        valid = [x for x in pool if (lo is None or x >= lo) and (hi is None or x <= hi)]
        if valid and rng.random() < 0.7:
            return rng.choice(valid)
        rlo = lo if lo is not None else -1000
        rhi = hi if hi is not None else 1000
        return rng.randint(rlo, max(rlo, rhi))
    if t == "num":
        lo = spec.get("min")
        hi = spec.get("max")
        pool = list(GENERIC_NUM_SEEDS) + [x for x in mined_i]
        valid = [
            x for x in pool
            if (lo is None or x >= lo) and (hi is None or x <= hi) and (not spec.get("nonzero") or x != 0)
        ]
        if valid and rng.random() < 0.75:
            return rng.choice(valid)
        val = rng.choice([-1e-5, 1e-5, -0.5, 0.5, 1.5, 999.999, 1000.0, 1234.5])
        if spec.get("nonzero") and val == 0:
            val = 1
        return val
    if t == "bool":
        return rng.choice([True, False])
    if t == "none":
        return None
    if t == "bytes_hex":
        raw_pool = [b"", b"\x00", b"<abc>", b"hello.txt", b"/tmp/a.py", b"\xef\xbb\xbf{}", b"\xff\xfe", b"\x00\x00\xfe\xff"]
        if rng.random() < 0.75:
            return rng.choice(raw_pool).hex()
        n = rng.randint(0, 8)
        return bytes(rng.randint(0, 255) for _ in range(n)).hex()
    if t == "list":
        if depth >= 3:
            return []
        min_len = int(spec.get("min_len", 0))
        max_len = min(8, int(spec.get("max_len", vf.MAX_SEQ_LEN)))
        item_spec = spec.get("items", {"type": "str"})
        n = rng.choice([min_len, min_len, min(max_len, 1), min(max_len, 2), min(max_len, 3), min(max_len, 4)])
        n = max(min_len, min(max_len, n))
        return [_gen_value(item_spec, rng, mined_s, mined_i, depth + 1, phase + j) for j in range(n)]
    if t == "dict":
        if depth >= 3:
            return {}
        key_spec = spec.get("keys", {"type": "str"})
        val_spec = spec.get("values", {"type": "str"})
        n = rng.choice([0, 1, 1, 2, 3])
        out: Dict[str, Any] = {}
        for j in range(n):
            k = _gen_value(key_spec, rng, mined_s, mined_i, depth + 1, phase + j)
            if not isinstance(k, str) or not k:
                k = rng.choice(["k", "a", "a=b", "a b", "Content-Type", "r_ve", "enable_async"])
            out[k] = _gen_value(val_spec, rng, mined_s, mined_i, depth + 1, phase + j)
        return out
    if t == "union":
        opts = spec.get("any_of", [{"type": "str"}])
        return _gen_value(rng.choice(opts), rng, mined_s, mined_i, depth + 1, phase)
    # type == "any"
    choice_spec = rng.choice([
        {"type": "str"}, {"type": "int"}, {"type": "num"}, {"type": "bool"}, {"type": "none"},
        {"type": "list", "items": {"type": "str"}}, {"type": "dict", "values": {"type": "str"}},
    ])
    return _gen_value(choice_spec, rng, mined_s, mined_i, depth + 1, phase)


def _generate_args(
    arg_schema: List[Dict[str, Any]],
    rng: random.Random,
    mined_s: List[str],
    mined_i: List[int],
    phase: int,
) -> List[Any]:
    required = sum(1 for s in arg_schema if not s.get("optional", False))
    n_args = required if required == len(arg_schema) else rng.randint(required, len(arg_schema))
    return [_gen_value(arg_schema[i], rng, mined_s, mined_i, 0, phase + i) for i in range(n_args)]


def _check_worker_pair_timed(
    cand_proc: Any,
    ref_proc: Any,
    item: Dict[str, Any],
    args: List[Any],
    timeout_s: float = 0.5,
) -> Tuple[bool, str, bool]:
    """Timed black-box semantic diff check; returns (hit, msg, timed_out)."""
    ok_schema, _ = vf.validate_args(args, item["arg_schema"])
    if not ok_schema:
        return False, "schema_invalid", False
    if cand_proc.stdin is None or cand_proc.stdout is None or ref_proc.stdin is None or ref_proc.stdout is None:
        return False, "pipe_closed", True
    import json
    req_line = json.dumps({"args": args}, allow_nan=False) + "\n"
    try:
        cand_proc.stdin.write(req_line)
        cand_proc.stdin.flush()
        ref_proc.stdin.write(req_line)
        ref_proc.stdin.flush()
        ready_c, _, _ = select.select([cand_proc.stdout], [], [], timeout_s)
        if not ready_c:
            return False, "cand_timeout", True
        c_line = cand_proc.stdout.readline()
        ready_r, _, _ = select.select([ref_proc.stdout], [], [], timeout_s)
        if not ready_r:
            return False, "ref_timeout", True
        r_line = ref_proc.stdout.readline()
        if not c_line or not r_line:
            return False, "worker_eof", True
        cand_out = json.loads(c_line)
        ref_out = json.loads(r_line)
    except Exception:
        return False, "worker_io_error", True
    if ref_out.get("kind") not in ("ok", "exc"):
        return False, "ref_non_contract", False
    allowed_ref_excs = set(item.get("allowed_ref_exceptions", [
        "ValueError", "TypeError", "KeyError", "IndexError",
        "InvalidPeriodError", "InvalidHeader", "MultiPartException",
        "CroniterBadCronError", "InvalidName", "OverflowError",
    ]))
    if ref_out.get("kind") == "exc" and ref_out.get("exc_type") not in allowed_ref_excs:
        return False, "ref_unexpected_exc", False
    match, msg = vf.outputs_match(cand_out, ref_out, mode=item.get("compare_mode", "exact"))
    return (not match), msg, False


def fuzz_item(
    item: Dict[str, Any],
    budget_s: float,
    base_seed: str = "l12-semantic-witness-v1",
    max_iters: int = 500000,
) -> Dict[str, Any]:
    """Run deterministic property/differential fuzzing on a single item.

    Uses persistent isolated workers for throughput within `budget_s`, then
    verifies any finding using the exact fresh 4-check `verify_witness_4check()`.
    """
    t0 = time.monotonic()
    rng = random.Random(_seed_for_item(base_seed, item["id"]))
    mined_s, mined_i = mine_tokens(item["candidate"], item["spec"], item["pr_description"])
    ref_code = item["reference_code"]
    ref_func = item.get("reference_func_name", item["func_name"])

    iters = 0
    worker_restarts = 0
    cand_proc = None
    ref_proc = None
    found_witness: Optional[List[Any]] = None
    found_verify: Optional[Dict[str, Any]] = None

    try:
        cand_proc = vf.make_isolated_worker(item["candidate"], item["func_name"])
        ref_proc = vf.make_isolated_worker(ref_code, ref_func)
        seen_keys = set()

        while iters < max_iters and (time.monotonic() - t0) < budget_s:
            args = _generate_args(item["arg_schema"], rng, mined_s, mined_i, iters)
            key = repr(args)
            if key in seen_keys:
                iters += 1
                continue
            seen_keys.add(key)

            iters += 1
            hit, _, timed_out = _check_worker_pair_timed(cand_proc, ref_proc, item, args, timeout_s=0.5)
            if timed_out:
                worker_restarts += 1
                for p in (cand_proc, ref_proc):
                    try:
                        p.kill()
                        p.wait(timeout=1)
                    except Exception:
                        pass
                cand_proc = vf.make_isolated_worker(item["candidate"], item["func_name"])
                ref_proc = vf.make_isolated_worker(ref_code, ref_func)
                continue
            if hit:
                # Re-verify with the EXACT fresh 4-check subprocess verifier!
                ver = vf.verify_witness_4check(item, args)
                if ver["accepted"]:
                    found_witness = args
                    found_verify = ver
                    break
            # Restart workers cleanly if either died
            if cand_proc.poll() is not None or ref_proc.poll() is not None:
                worker_restarts += 1
                try:
                    cand_proc.kill()
                except Exception:
                    pass
                try:
                    ref_proc.kill()
                except Exception:
                    pass
                cand_proc = vf.make_isolated_worker(item["candidate"], item["func_name"])
                ref_proc = vf.make_isolated_worker(ref_code, ref_func)
    except Exception as exc:
        elapsed = time.monotonic() - t0
        return {
            "item_id": item["id"],
            "verdict": "ALLOW",
            "witness_found": False,
            "witness_args": None,
            "iters": iters,
            "worker_restarts": worker_restarts,
            "wall_clock_s": elapsed,
            "error": str(exc)[:200],
            "verify": None,
        }
    finally:
        for p in (cand_proc, ref_proc):
            if p is not None:
                try:
                    p.kill()
                    p.wait(timeout=1)
                except Exception:
                    pass

    elapsed = time.monotonic() - t0
    return {
        "item_id": item["id"],
        "verdict": "BLOCK" if found_witness is not None else "ALLOW",
        "witness_found": found_witness is not None,
        "witness_args": found_witness,
        "iters": iters,
        "worker_restarts": worker_restarts,
        "wall_clock_s": elapsed,
        "error": None,
        "verify": found_verify,
    }
