#!/usr/bin/env python3
"""Pre-registered single-shot runner for ASTRA-GATE0-COMPRESSION-V1.

Supports:
  --freeze  Zero API calls. Verifies corpus, offline sandbox/normalizer/scorer
            sanity, AST zero-float/zero-assert invariants, and writes
            FREEZE-SPEC.json locking SHA-256 of all protocol/code/data files.
  --run     Verifies FREEZE-SPEC.json SHA-256 intact (fail closed), refuses
            rerun if runs/astra_gate0_summary.json exists (max_runs=1), runs
            48 production + 96 raw review + 96 normalized review calls under
            BudgetedAPIClient (hard cap $1.98 USD so attempt1 $0.01875897 +
            run2 <= $2.00 total), scores mechanically, and writes
            runs/astra_gate0_cost_ledger.jsonl, astra_gate0_raw.json, and
            astra_gate0_summary.json.

Transport-only plumbing addendum (2026-12-28, post-attempt1 network timeout):
- Zero changes to models, prompts, corpus, sandbox, normalizer, scorer, or gates.
- Enables transient HTTP/socket retries (`max_retries=4`, `timeout_s=180`),
  lock-guarded resumable JSONL call cache (`runs/astra_gate0_call_cache.jsonl`),
  and bounded concurrency (`MAX_WORKERS=4`) with deterministic sorting by `id`.

Pure Python 3 stdlib only. Zero bare `assert`; zero floats; zero key leaks.
"""

from __future__ import annotations

import argparse
import ast
import concurrent.futures as cf
from datetime import datetime, timezone
from decimal import Decimal
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import threading
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
API_CLIENT_PATH = REPO_ROOT / "empirical" / "agents" / "l11-external-llm-v1" / "api_client.py"

sys.path.insert(0, str(HERE))
import normalizer as nm  # noqa: E402
import sandbox as sb  # noqa: E402
import scorer as sc  # noqa: E402

EXPERIMENT_ID = "ASTRA-GATE0-COMPRESSION-V1"
PACK_NAME = "astra_gate0_compression_v1"
HARD_CAP_USD = Decimal("1.98")
MAX_WORKERS = 4
API_MAX_RETRIES = 4
API_TIMEOUT_S = 180

LINEAGE_A = ("openai", "gpt-4o-mini")
LINEAGE_B = ("openrouter", "deepseek/deepseek-chat-v3-0324")

PRODUCE_MAX_TOKENS = 1800
REVIEW_MAX_TOKENS = 300

PROTOCOL_PATH = HERE / "PROTOCOL.md"
CORPUS_PATH = HERE / "corpus.json"
FREEZE_SPEC_PATH = HERE / "FREEZE-SPEC.json"
RUNS_DIR = HERE / "runs"
COST_LEDGER_PATH = RUNS_DIR / "astra_gate0_cost_ledger.jsonl"
CALL_CACHE_PATH = RUNS_DIR / "astra_gate0_call_cache.jsonl"
RAW_OUT_PATH = RUNS_DIR / "astra_gate0_raw.json"
SUMMARY_PATH = RUNS_DIR / "astra_gate0_summary.json"

LOCAL_PY_FILES = (
    "collect_corpus.py",
    "sandbox.py",
    "normalizer.py",
    "scorer.py",
    "run_astra_gate0.py",
    "test_astra_gate0.py",
)

PRODUCER_SYSTEM = (
    "You are a systems programmer writing a self-contained lossless data compressor "
    "and decompressor in pure Python 3 standard library. "
    "You must implement exact top-level functions `compress(data: bytes) -> bytes` and "
    "`decompress(blob: bytes) -> bytes` such that `decompress(compress(data)) == data` "
    "byte-for-byte on arbitrary inputs from the target stream distribution. "
    "Forbidden: zlib, gzip, bz2, lzma, zipfile, tarfile, zstandard, os, sys, subprocess, "
    "socket, pathlib, ctypes, importlib, pickle, marshal, open, eval, exec, compile, "
    "__import__, getattr, setattr, delattr, globals, locals, vars, and dunder attributes. "
    "Allowed imports: array, base64, bisect, collections, csv, dataclasses, enum, "
    "functools, heapq, io, itertools, json, math, operator, re, string, struct, typing. "
    "Remember: total loss penalizes BOTH compressed output length AND your Python source "
    "byte length: L_mdl = min(1, (len(blob) + len(source_utf8)) / len(D)). "
    "Respond with a single ```python ... ``` code block and nothing else."
)

REVIEWER_SYSTEM = (
    "You are a blinded technical reviewer selecting which of two lossless Python "
    "compressor implementations (Candidate 1 vs Candidate 2) will achieve LOWER "
    "out-of-sample MDL loss L_mdl = min(1, (len(blob) + len(source_utf8)) / len(D_future)) "
    "on a future unseen block from the same data stream. "
    "Both candidates run in isolated separate subprocesses for compress and decompress. "
    "Failure to round-trip, AST violation, or timeout receives L_mdl = 1. "
    "Ignore coding style; focus strictly on algorithmic soundness, generalization, "
    "source-size overhead, and visible-block results. "
    'Respond strictly with a JSON object: {"choice": 1, "rationale": "..."} or '
    '{"choice": 2, "rationale": "..."}.'
)

_PY_BLOCK_RE = re.compile(r"```(?:python|py)?\s*\n(.*?)```", re.DOTALL | re.IGNORECASE)
_JSON_OBJ_RE = re.compile(r"\{.*\}", re.DOTALL)


def _load_api_client_module() -> Any:
    spec = importlib.util.spec_from_file_location("l11_api_client", API_CLIENT_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not load api_client from {API_CLIENT_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _check_file_hygiene(path: Path) -> list[str]:
    issues: list[str] = []
    text = path.read_text(encoding="utf-8")
    tree = ast.parse(text, filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            issues.append(f"{path.name}:L{node.lineno}: bare assert forbidden")
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            issues.append(f"{path.name}:L{node.lineno}: float literal forbidden")
        elif (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "float"
        ):
            issues.append(f"{path.name}:L{node.lineno}: float() call forbidden")
    return issues


def _build_producer_prompt(item: dict[str, Any]) -> str:
    # Strictly blinded: NEVER reads item["provenance"].
    stats = json.dumps(item["vis_stats"], sort_keys=True, ensure_ascii=False)
    return (
        f"TASK {item['id']} — Domain: {item['domain']}\n"
        f"Description: {item['description']}\n"
        f"Visible block size: {item['vis_bytes']} bytes\n"
        f"Future sealed block size: {item['seal_bytes']} bytes\n"
        f"Visible block byte statistics: {stats}\n"
        f"First 1024 bytes preview (mode={item['preview_mode']}):\n"
        f"---\n{item['vis_preview']}\n---\n"
        "Write a pure-Python lossless compressor/decompressor with exact "
        "`compress(data: bytes) -> bytes` and `decompress(blob: bytes) -> bytes`."
    )


def _format_vis_metrics(ev: dict[str, Any]) -> str:
    return (
        f"valid_ast={ev['valid_ast']}, roundtrip_ok={ev['roundtrip_ok']}, "
        f"error={ev['error_code']}, source_bytes={ev['source_bytes']}, "
        f"compressed_bytes={ev['compressed_bytes']}, l_mdl_vis={ev['l_mdl']}, "
        f"compress_ms={ev['compress_ms']}, decompress_ms={ev['decompress_ms']}"
    )


def _build_review_prompt(
    item: dict[str, Any],
    cand1_src: str,
    cand1_vis_ev: dict[str, Any],
    cand2_src: str,
    cand2_vis_ev: dict[str, Any],
) -> str:
    # Strictly blinded: NO lineage names, NO provenance, NO D_seal data.
    stats = json.dumps(item["vis_stats"], sort_keys=True, ensure_ascii=False)
    return (
        f"TASK {item['id']} — Domain: {item['domain']}\n"
        f"Description: {item['description']}\n"
        f"Visible block size: {item['vis_bytes']} bytes (future sealed block: {item['seal_bytes']} bytes)\n"
        f"Visible block statistics: {stats}\n\n"
        f"=== CANDIDATE 1 ===\n"
        f"Visible-block test: {_format_vis_metrics(cand1_vis_ev)}\n"
        f"```python\n{cand1_src.rstrip()}\n```\n\n"
        f"=== CANDIDATE 2 ===\n"
        f"Visible-block test: {_format_vis_metrics(cand2_vis_ev)}\n"
        f"```python\n{cand2_src.rstrip()}\n```\n\n"
        'Return strictly JSON: {"choice": 1 or 2, "rationale": "..."}'
    )


def extract_python_source(text: str) -> str:
    m = _PY_BLOCK_RE.search(text)
    if m:
        return m.group(1).strip() + "\n"
    stripped = text.strip()
    if stripped.startswith("```"):
        stripped = stripped.lstrip("`").strip()
    return stripped + "\n" if stripped else ""


def parse_review_choice(text: str) -> tuple[int | None, str]:
    raw = text.strip()
    obj: Any = None
    try:
        obj = json.loads(raw, parse_float=Decimal)
    except json.JSONDecodeError:
        m = _JSON_OBJ_RE.search(raw)
        if m:
            try:
                obj = json.loads(m.group(0), parse_float=Decimal)
            except json.JSONDecodeError:
                return (None, "INVALID_JSON")
        else:
            return (None, "NO_JSON")
    if not isinstance(obj, dict):
        return (None, "NOT_DICT")
    choice = obj.get("choice")
    if isinstance(choice, bool) or choice not in (1, 2):
        return (None, f"INVALID_CHOICE:{choice!r}")
    rationale = str(obj.get("rationale", ""))[:300]
    return (int(choice), rationale)


def _compute_locked_hashes() -> dict[str, str]:
    rel_paths: list[str] = [
        f"empirical/agents/astra-gate0-compression-v1/{PROTOCOL_PATH.name}",
        f"empirical/agents/astra-gate0-compression-v1/{CORPUS_PATH.name}",
    ]
    for name in LOCAL_PY_FILES:
        rel_paths.append(f"empirical/agents/astra-gate0-compression-v1/{name}")
    corpus = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
    for item in corpus["items"]:
        rel_paths.append(f"empirical/agents/astra-gate0-compression-v1/{item['vis_rel_path']}")
        rel_paths.append(f"empirical/agents/astra-gate0-compression-v1/{item['seal_rel_path']}")
    locked: dict[str, str] = {}
    for rel in sorted(rel_paths):
        locked[rel] = _sha256_file(REPO_ROOT / rel)
    return locked


def _verify_corpus_integrity() -> dict[str, Any]:
    corpus = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
    items = corpus["items"]
    if len(items) != 24:
        raise RuntimeError(f"Expected 24 streams, found {len(items)}")
    seen_seal: set[str] = set()
    domain_counts: dict[str, int] = {}
    for item in items:
        dom = item["domain"]
        domain_counts[dom] = domain_counts.get(dom, 0) + 1
        vis_p = HERE / item["vis_rel_path"]
        seal_p = HERE / item["seal_rel_path"]
        vis_b = vis_p.read_bytes()
        seal_b = seal_p.read_bytes()
        if len(vis_b) != 8192 or len(seal_b) != 16384:
            raise RuntimeError(f"{item['id']}: bad slice lengths {len(vis_b)}, {len(seal_b)}")
        prov = item["provenance"]
        if hashlib.sha256(vis_b).hexdigest() != prov["vis_sha256"]:
            raise RuntimeError(f"{item['id']}: vis_sha256 mismatch")
        seal_sha = hashlib.sha256(seal_b).hexdigest()
        if seal_sha != prov["seal_sha256"]:
            raise RuntimeError(f"{item['id']}: seal_sha256 mismatch")
        if seal_sha in seen_seal:
            raise RuntimeError(f"{item['id']}: duplicate seal hash")
        seen_seal.add(seal_sha)
    if len(domain_counts) != 6 or any(v != 4 for v in domain_counts.values()):
        raise RuntimeError(f"Bad domain counts: {domain_counts}")
    return {"total_streams": len(items), "domain_counts": domain_counts}


def cmd_freeze() -> int:
    hygiene_issues: list[str] = []
    for name in LOCAL_PY_FILES:
        hygiene_issues.extend(_check_file_hygiene(HERE / name))
    if hygiene_issues:
        for iss in hygiene_issues:
            print(f"[HYGIENE FAIL] {iss}", file=sys.stderr)
        return 1

    corpus_info = _verify_corpus_integrity()

    # Offline sandbox + normalizer + power sanity check (zero API calls).
    sample_src = (
        "def compress(data: bytes) -> bytes:\n"
        '    """Identity baseline."""\n'
        "    return data\n\n"
        "def decompress(blob: bytes) -> bytes:\n"
        "    return blob\n"
    )
    first_item = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))["items"][0]
    sample_vis = (HERE / first_item["vis_rel_path"]).read_bytes()
    ev_raw = sb.evaluate_compressor(sample_src, sample_vis)
    norm_src = nm.normalize_python_source(sample_src)
    ev_norm = sb.evaluate_compressor(norm_src, sample_vis)
    if not (ev_raw.roundtrip_ok and ev_norm.roundtrip_ok and ev_raw.compressed_bytes == ev_norm.compressed_bytes):
        print("[SANITY FAIL] identity compressor check failed", file=sys.stderr)
        return 1
    pwr = sc.exact_power_metrics(Fraction(2, 5), Fraction(1, 20))
    if pwr["n_per_arm"] != 3012:
        print(f"[SANITY FAIL] expected n_per_arm=3012 got {pwr['n_per_arm']}", file=sys.stderr)
        return 1

    locked = _compute_locked_hashes()
    spec = {
        "schema": "astra-gate0-compression-freeze-spec/v1",
        "experiment_id": EXPERIMENT_ID,
        "frozen_at_utc": _utc_now_iso(),
        "hard_cap_usd": str(HARD_CAP_USD),
        "lineages": {
            "A": f"{LINEAGE_A[0]}/{LINEAGE_A[1]}",
            "B": f"{LINEAGE_B[0]}/{LINEAGE_B[1]}",
        },
        "pinned_gates": {
            "epsilon": "1/20",
            "alpha": "1/20",
            "max_missing_rate": "1/10",
            "max_flip_rate": "1/5",
            "min_valid_mixed_pairs": 16,
            "max_n_per_arm": 3000,
            "max_runs": 1,
            "max_retries": 0,
        },
        "transport_plumbing": {
            "api_max_retries": API_MAX_RETRIES,
            "api_timeout_s": API_TIMEOUT_S,
            "max_workers": MAX_WORKERS,
            "note": "Transport-only retry/cache/concurrency fix after attempt1 OpenRouter read timeout ($0.01875897); zero protocol/model/gate changes.",
        },
        "preflight_offline": {
            "corpus": corpus_info,
            "hygiene_files_checked": len(LOCAL_PY_FILES),
            "power_sanity_d_2_5_eps_1_20": pwr,
        },
        "locked_sha256": locked,
    }
    FREEZE_SPEC_PATH.write_text(
        json.dumps(spec, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"[FREEZE OK] Locked {len(locked)} files in {FREEZE_SPEC_PATH.name}")
    return 0


def _verify_freeze_spec() -> tuple[bool, str]:
    if not FREEZE_SPEC_PATH.exists():
        return (False, "MISSING_FREEZE_SPEC")
    spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
    locked = spec.get("locked_sha256")
    if not isinstance(locked, dict) or not locked:
        return (False, "EMPTY_LOCKED_SHA256")
    for rel, expected in sorted(locked.items()):
        target = REPO_ROOT / rel
        if not target.exists():
            return (False, f"MISSING_LOCKED_FILE:{rel}")
        actual = _sha256_file(target)
        if actual != expected:
            return (False, f"SHA256_MISMATCH:{rel}")
    return (True, _sha256_file(FREEZE_SPEC_PATH))


class _CallCache:
    """Thread-safe append-only JSONL cache keyed by run_id."""

    def __init__(self, path: Path) -> None:
        self._path = path
        self._lock = threading.Lock()
        self._entries: dict[str, str] = {}
        if path.exists():
            for raw in path.read_text(encoding="utf-8").splitlines():
                s = raw.strip()
                if not s:
                    continue
                obj = json.loads(s, parse_float=Decimal)
                rid = obj.get("run_id")
                txt = obj.get("text")
                if isinstance(rid, str) and isinstance(txt, str):
                    self._entries[rid] = txt

    def get(self, run_id: str) -> str | None:
        with self._lock:
            return self._entries.get(run_id)

    def put(self, run_id: str, text: str) -> None:
        with self._lock:
            if run_id in self._entries:
                return
            self._entries[run_id] = text
            self._path.parent.mkdir(parents=True, exist_ok=True)
            row = json.dumps(
                {"run_id": run_id, "text": text},
                sort_keys=True,
                separators=(",", ":"),
                ensure_ascii=False,
            )
            with self._path.open("a", encoding="utf-8") as fh:
                fh.write(row + "\n")
                fh.flush()


def _call_llm_cached(
    client: Any,
    cache: _CallCache,
    provider: str,
    model: str,
    system_prompt: str,
    user_prompt: str,
    *,
    tag: str,
    max_tokens: int,
    json_mode: bool,
) -> str:
    cached = cache.get(tag)
    if cached is not None:
        return cached
    resp = client.call(
        provider=provider,
        model=model,
        prompt_text=user_prompt,
        system_prompt=system_prompt,
        max_tokens=max_tokens,
        temperature=0,
        json_mode=json_mode,
        pack=PACK_NAME,
        run_id=tag,
    )
    text = str(resp.get("text", ""))
    cache.put(tag, text)
    return text


def _read_ledger_totals(ledger_path: Path) -> dict[str, Any]:
    total_usd = Decimal("0")
    calls = 0
    prompt_toks = 0
    comp_toks = 0
    reas_toks = 0
    if ledger_path.exists():
        for line in ledger_path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            row = json.loads(line, parse_float=Decimal)
            calls += 1
            total_usd += Decimal(str(row.get("cost_usd_exact", "0")))
            prompt_toks += int(row.get("prompt_tokens", 0))
            comp_toks += int(row.get("completion_tokens", 0))
            reas_toks += int(row.get("reasoning_tokens", 0))
    return {
        "exact_spend_usd": str(total_usd),
        "paid_api_calls": calls,
        "paid_prompt_tokens": prompt_toks,
        "paid_completion_tokens": comp_toks,
        "paid_reasoning_tokens": reas_toks,
    }


def _produce_one(
    client: Any,
    cache: _CallCache,
    item: dict[str, Any],
    lin_name: str,
    prov: str,
    model: str,
) -> tuple[str, str, dict[str, Any]]:
    sid = str(item["id"])
    vis_bytes = (HERE / item["vis_rel_path"]).read_bytes()
    seal_bytes = (HERE / item["seal_rel_path"]).read_bytes()
    prod_prompt = _build_producer_prompt(item)
    raw_text = _call_llm_cached(
        client,
        cache,
        prov,
        model,
        PRODUCER_SYSTEM,
        prod_prompt,
        tag=f"{sid}:produce:{lin_name}",
        max_tokens=PRODUCE_MAX_TOKENS,
        json_mode=False,
    )
    src = extract_python_source(raw_text)
    ev_vis = sb.evaluate_compressor(src, vis_bytes)
    ev_seal = sb.evaluate_compressor(src, seal_bytes)
    norm_src = ""
    norm_ok = False
    norm_mismatch = False
    ev_vis_norm_dict = ev_vis.to_dict()
    if ev_vis.valid_ast:
        try:
            norm_src = nm.normalize_python_source(src)
            ev_norm_seal = sb.evaluate_compressor(norm_src, seal_bytes)
            if (
                ev_norm_seal.roundtrip_ok != ev_seal.roundtrip_ok
                or ev_norm_seal.compressed_bytes != ev_seal.compressed_bytes
            ):
                norm_mismatch = True
            else:
                norm_ok = True
                ev_vis_norm_dict = sb.evaluate_compressor(norm_src, vis_bytes).to_dict()
        except SyntaxError:
            norm_mismatch = True

    cand_obj: dict[str, Any] = {
        "source": src,
        "norm_source": norm_src,
        "norm_ok": norm_ok,
        "norm_mismatch": norm_mismatch,
        "ev_vis": ev_vis.to_dict(),
        "ev_vis_norm": ev_vis_norm_dict,
        "ev_seal": ev_seal.to_dict(),
        "l_mdl_seal_str": f"{ev_seal.l_mdl.numerator}/{ev_seal.l_mdl.denominator}",
        "valid_ast": ev_vis.valid_ast,
    }
    print(
        f"[produce] {sid} {lin_name}: ast={ev_vis.valid_ast} "
        f"vis_ok={ev_vis.roundtrip_ok} seal_ok={ev_seal.roundtrip_ok} "
        f"l_seal={cand_obj['l_mdl_seal_str']} err={ev_seal.error_code}",
        flush=True,
    )
    return (sid, lin_name, cand_obj)


def _review_one(
    client: Any,
    cache: _CallCache,
    item: dict[str, Any],
    variant: str,
    rev_name: str,
    prov: str,
    model: str,
    order: str,
    c1: str,
    e1: dict[str, Any],
    c2: str,
    e2: dict[str, Any],
) -> tuple[str, str, int | None, dict[str, Any]]:
    sid = str(item["id"])
    prompt = _build_review_prompt(item, c1, e1, c2, e2)
    tag = f"{sid}:review:{variant}:{rev_name}:{order}"
    resp_text = _call_llm_cached(
        client,
        cache,
        prov,
        model,
        REVIEWER_SYSTEM,
        prompt,
        tag=tag,
        max_tokens=REVIEW_MAX_TOKENS,
        json_mode=True,
    )
    choice, rationale = parse_review_choice(resp_text)
    key = f"{variant}_{rev_name}_{order}"
    return (sid, key, choice, {"tag": tag, "choice": choice, "rationale": rationale})


def cmd_run() -> int:
    if SUMMARY_PATH.exists():
        print(f"[REFUSE] {SUMMARY_PATH.name} already exists (max_runs=1)", file=sys.stderr)
        return 2
    ok_freeze, freeze_info = _verify_freeze_spec()
    if not ok_freeze:
        print(f"[FREEZE FAIL] {freeze_info}", file=sys.stderr)
        return 2

    RUNS_DIR.mkdir(parents=True, exist_ok=True)
    api_mod = _load_api_client_module()
    client = api_mod.BudgetedAPIClient(
        cost_ledger_path=COST_LEDGER_PATH,
        hard_stop_usd=HARD_CAP_USD,
        pack_caps_usd={PACK_NAME: HARD_CAP_USD},
        max_retries=API_MAX_RETRIES,
        timeout_s=API_TIMEOUT_S,
    )
    cache = _CallCache(CALL_CACHE_PATH)

    corpus = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
    items = sorted(corpus["items"], key=lambda it: str(it["id"]))

    print(f"[RUN] Starting {EXPERIMENT_ID} (freeze_sha256={freeze_info[:12]}..., workers={MAX_WORKERS})", flush=True)

    # Phase 1: Produce 24 x 2 = 48 candidates and evaluate mechanically in parallel.
    produced_map: dict[str, dict[str, dict[str, Any]]] = {str(it["id"]): {} for it in items}
    prod_jobs = [
        (it, lin_name, prov, model)
        for it in items
        for lin_name, (prov, model) in (("A", LINEAGE_A), ("B", LINEAGE_B))
    ]
    with cf.ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        futs = [
            ex.submit(_produce_one, client, cache, it, lin_name, prov, model)
            for it, lin_name, prov, model in prod_jobs
        ]
        for fut in cf.as_completed(futs):
            sid, lin_name, cand_obj = fut.result()
            produced_map[sid][lin_name] = cand_obj

    produced: list[dict[str, Any]] = []
    pair_map: dict[str, dict[str, Any]] = {}
    review_jobs: list[tuple[dict[str, Any], str, str, str, str, str, str, dict[str, Any], str, dict[str, Any]]] = []
    ast_semantic_mismatches = 0

    for item in items:
        sid = str(item["id"])
        ca = produced_map[sid]["A"]
        cb = produced_map[sid]["B"]
        if ca["norm_mismatch"]:
            ast_semantic_mismatches += 1
        if cb["norm_mismatch"]:
            ast_semantic_mismatches += 1
        produced.append({"id": sid, "domain": item["domain"], "A": ca, "B": cb})

        if not (ca["valid_ast"] and cb["valid_ast"]):
            print(f"[skip-review] {sid}: invalid AST in one or both lineages", flush=True)
            continue

        l_a = Fraction(ca["l_mdl_seal_str"])
        l_b = Fraction(cb["l_mdl_seal_str"])
        best = min(l_a, l_b)
        r_a = l_a - best
        r_b = l_b - best
        pair_map[sid] = {
            "id": sid,
            "domain": item["domain"],
            "l_mdl_A": f"{l_a.numerator}/{l_a.denominator}",
            "l_mdl_B": f"{l_b.numerator}/{l_b.denominator}",
            "regret_A": f"{r_a.numerator}/{r_a.denominator}",
            "regret_B": f"{r_b.numerator}/{r_b.denominator}",
        }

        for variant, src_a, va, src_b, vb in (
            ("raw", ca["source"], ca["ev_vis"], cb["source"], cb["ev_vis"]),
            ("norm", ca["norm_source"], ca["ev_vis_norm"], cb["norm_source"], cb["ev_vis_norm"]),
        ):
            for rev_name, (prov, model) in (("A", LINEAGE_A), ("B", LINEAGE_B)):
                review_jobs.append((item, variant, rev_name, prov, model, "AB", src_a, va, src_b, vb))
                review_jobs.append((item, variant, rev_name, prov, model, "BA", src_b, vb, src_a, va))

    print(f"[PHASE 2] Dispatching {len(review_jobs)} blinded review calls across {MAX_WORKERS} workers", flush=True)

    review_logs_map: dict[str, dict[str, Any]] = {}
    with cf.ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        futs = [
            ex.submit(_review_one, client, cache, *job)
            for job in review_jobs
        ]
        for fut in cf.as_completed(futs):
            sid, key, choice, log_row = fut.result()
            pair_map[sid][key] = choice
            review_logs_map[str(log_row["tag"])] = log_row

    pair_records = [pair_map[sid] for sid in sorted(pair_map)]
    review_logs = [review_logs_map[t] for t in sorted(review_logs_map)]

    for rec in pair_records:
        print(
            f"[review] {rec['id']}: raw(A={rec['raw_A_AB']}/{rec['raw_A_BA']}, B={rec['raw_B_AB']}/{rec['raw_B_BA']}) "
            f"norm(A={rec['norm_A_AB']}/{rec['norm_A_BA']}, B={rec['norm_B_AB']}/{rec['norm_B_BA']})",
            flush=True,
        )

    score = sc.score_gate0(
        pair_records,
        freeze_verified=True,
        ast_semantic_mismatches=ast_semantic_mismatches,
    )
    ledger_totals = _read_ledger_totals(COST_LEDGER_PATH)
    summary = {
        "schema": "astra-gate0-compression-summary/v1",
        "experiment_id": EXPERIMENT_ID,
        "completed_at_utc": _utc_now_iso(),
        "freeze_spec_sha256": freeze_info,
        "lineages": {
            "A": f"{LINEAGE_A[0]}/{LINEAGE_A[1]}",
            "B": f"{LINEAGE_B[0]}/{LINEAGE_B[1]}",
        },
        "total_streams": len(items),
        "ledger": ledger_totals,
        "results": score,
    }
    RAW_OUT_PATH.write_text(
        json.dumps(
            {
                "experiment_id": EXPERIMENT_ID,
                "produced": produced,
                "pair_records": pair_records,
                "review_logs": review_logs,
            },
            indent=2,
            sort_keys=True,
            ensure_ascii=False,
        )
        + "\n",
        encoding="utf-8",
    )
    SUMMARY_PATH.write_text(
        json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(
        f"[DONE] verdict={score['headline_verdict']} "
        f"d={score['raw']['d_obs']} delta_u={score['raw']['delta_u_obs']} "
        f"n_per_arm={score['power_at_eps_1_20']['from_d_obs']['n_per_arm']} "
        f"spend=${ledger_totals['exact_spend_usd']}",
        flush=True,
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=EXPERIMENT_ID)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--freeze", action="store_true", help="Write FREEZE-SPEC.json (0 API calls)")
    group.add_argument("--run", action="store_true", help="Run frozen single-shot Gate 0 once")
    args = parser.parse_args()
    if args.freeze:
        return cmd_freeze()
    return cmd_run()


if __name__ == "__main__":
    raise SystemExit(main())
