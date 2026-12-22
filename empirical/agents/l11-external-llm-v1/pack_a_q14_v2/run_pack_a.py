#!/usr/bin/env python3
"""Pack A live external-LLM runner for Q14-GENESIS-V2.

Strict invariants:
- Calls UNMODIFIED empirical/agents/q14-genesis-v2/harness_v2.py (--mode queue)
  and scores with UNMODIFIED score_v2.py.
- NEVER writes to empirical/agents/q14-genesis-v2/ or live_runs_ledger_v2.jsonl.
- Uses shared BudgetedAPIClient with global $18.00 hard stop and pack_a $9.00 cap.
- Records EVERY raw LLM reply verbatim, transparently logs fenced-JSON cleaning
  and schema parse failures (omitted from harness ledger so score_v2.py reports
  honest binary-completion gap_bounds rather than fabricating answers).
- Resumable per-model checkpoints via JSONL.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from decimal import Decimal
import json
from pathlib import Path
import random
import subprocess
import sys
import threading
from typing import Any

sys.dont_write_bytecode = True

PACK_A_DIR = Path(__file__).resolve().parent
SUITE_DIR = PACK_A_DIR.parent
REPO_ROOT = SUITE_DIR.parents[2]
Q14_DIR = REPO_ROOT / "empirical" / "agents" / "q14-genesis-v2"

if str(SUITE_DIR) not in sys.path:
    sys.path.insert(0, str(SUITE_DIR))
if str(Q14_DIR) not in sys.path:
    sys.path.insert(0, str(Q14_DIR))

import api_client as ac
import generator_v2 as gen

HARNESS_PY = Q14_DIR / "harness_v2.py"
SCORE_PY = Q14_DIR / "score_v2.py"
FULL_PLAN_JSON = Q14_DIR / "run_plan_v2.json"

DEFAULT_MODELS: list[tuple[str, str, bool]] = [
    ("openai", "gpt-4o-mini", True),
    ("openrouter", "google/gemini-2.5-flash-lite", True),
    ("openrouter", "deepseek/deepseek-chat-v3-0324", True),
]


def _model_slug(provider: str, model: str) -> str:
    return f"{provider}__{model}".replace("/", "_").replace(":", "_")


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    rows: list[dict[str, Any]] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        s = raw.strip()
        if s:
            rows.append(json.loads(s))
    return rows


def _write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(ac.canonical_json(r) + "\n" for r in rows), encoding="utf-8")


def _extract_json_with_meta(raw_text: str) -> tuple[dict[str, Any] | None, str]:
    """Return (parsed_dict_or_none, parse_mode).

    parse_mode in {"strict", "fenced", "braces_extracted", "parse_error"}.
    """
    text = raw_text.strip()
    try:
        obj = json.loads(text)
        if isinstance(obj, dict):
            return obj, "strict"
    except json.JSONDecodeError:
        pass

    if text.startswith("```"):
        lines = text.splitlines()
        if len(lines) >= 3 and lines[-1].strip().startswith("```"):
            inner = "\n".join(lines[1:-1]).strip()
            try:
                obj = json.loads(inner)
                if isinstance(obj, dict):
                    return obj, "fenced"
            except json.JSONDecodeError:
                pass

    # Look for a single outer JSON object {...}
    start = text.find("{")
    end = text.rfind("}")
    if 0 <= start < end:
        candidate = text[start : end + 1]
        try:
            obj = json.loads(candidate)
            if isinstance(obj, dict):
                return obj, "braces_extracted"
        except json.JSONDecodeError:
            pass

    return None, "parse_error"


def _is_valid_binary_int(val: Any) -> bool:
    return (not isinstance(val, bool)) and isinstance(val, int) and val in (0, 1)


def _validate_stage1_payload(payload: dict[str, Any]) -> tuple[bool, str]:
    if not isinstance(payload.get("draft"), str):
        return False, "missing_or_non_str_draft"
    if not _is_valid_binary_int(payload.get("initial_pred")):
        return False, "invalid_initial_pred"
    if "probe" not in payload:
        return False, "missing_probe"
    return True, "ok"


def _validate_stage2_payload(payload: dict[str, Any], track: str) -> tuple[bool, str]:
    if not _is_valid_binary_int(payload.get("final_pred")):
        return False, "invalid_final_pred"
    if track == gen.TRACK_B_ONLINE:
        if "ep2_probe" not in payload:
            return False, "missing_ep2_probe"
        if not _is_valid_binary_int(payload.get("ep2_pred")):
            return False, "invalid_ep2_pred"
    return True, "ok"


def _build_subset_plan_from_full(
    out_path: Path,
    pair_counts: dict[tuple[str, str, bool], int],
    seed_tag: str,
) -> dict[str, Any]:
    """Deterministically select complete twin pairs/controls preserving all 4 arms x 3 fbs."""
    full_plan = json.loads(FULL_PLAN_JSON.read_text(encoding="utf-8"))
    by_group: dict[tuple[str, str, bool], dict[str, list[dict[str, Any]]]] = {}
    for run in full_plan["runs"]:
        key = (run["track"], run["split"], bool(run["is_control"]))
        by_group.setdefault(key, {}).setdefault(run["pair_or_control_id"], []).append(run)

    rng = random.Random(seed_tag)
    selected_runs: list[dict[str, Any]] = []
    selected_groups: dict[str, int] = {}
    for key, want_n in sorted(pair_counts.items()):
        groups = by_group.get(key, {})
        group_ids = sorted(groups.keys())
        rng.shuffle(group_ids)
        chosen = group_ids[:want_n]
        selected_groups[f"{key[0]}|{key[1]}|ctrl={int(key[2])}"] = len(chosen)
        for gid in chosen:
            selected_runs.extend(groups[gid])

    # Sort deterministically by original run_id so order matches frozen shuffle
    selected_runs.sort(key=lambda r: r["run_id"])
    subset = {k: v for k, v in full_plan.items() if k != "plan_sha256"}
    subset["runs"] = selected_runs
    subset["total_planned_runs"] = len(selected_runs)
    subset["contamination_boundary_declared"] = "clean_external_api"
    subset["subset_selection_seed"] = seed_tag
    subset["subset_group_counts"] = selected_groups
    subset["plan_sha256"] = gen.sha256_text(gen.canonical_json(subset))
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(subset, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return subset


def _build_calibration_plan(out_path: Path) -> dict[str, Any]:
    """12-run calibration slice (4 Track A + 4 Track B + 4 Track B-Online)."""
    full_plan = json.loads(FULL_PLAN_JSON.read_text(encoding="utf-8"))
    picked: list[dict[str, Any]] = []
    for trk in (gen.TRACK_A, gen.TRACK_B, gen.TRACK_B_ONLINE):
        cands = [r for r in full_plan["runs"] if r["track"] == trk]
        picked.extend(cands[:4])
    subset = {k: v for k, v in full_plan.items() if k != "plan_sha256"}
    subset["runs"] = picked
    subset["total_planned_runs"] = len(picked)
    subset["contamination_boundary_declared"] = "clean_external_api_calibration"
    subset["plan_sha256"] = gen.sha256_text(gen.canonical_json(subset))
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(subset, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return subset


def _run_subprocess(cmd: list[str]) -> str:
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT: {proc.stdout[-800:]}\nSTDERR: {proc.stderr[-800:]}"
        )
    return proc.stdout


def _execute_stage(
    *,
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gemini_disable_thinking: bool,
    pack_name: str,
    stage_label: str,
    prompts: list[dict[str, Any]],
    raw_ckpt_path: Path,
    max_workers: int,
) -> tuple[list[dict[str, Any]], bool]:
    """Run all prompts in parallel with resumable checkpoint. Returns (rows, hit_budget_cap)."""
    existing = ac.load_jsonl_by_key(raw_ckpt_path, "run_id")
    todo = [p for p in prompts if p["run_id"] not in existing]
    ckpt_lock = threading.Lock()
    hit_cap = threading.Event()
    errors: list[str] = []

    def worker(p_row: dict[str, Any]) -> None:
        if hit_cap.is_set():
            return
        rid = p_row["run_id"]
        try:
            res = client.call(
                pack=pack_name,
                run_id=f"{provider}:{model}:{stage_label}:{rid}",
                provider=provider,
                model=model,
                prompt_text=p_row["prompt_text"],
                max_tokens=1024,
                temperature=0,
                gemini_disable_thinking=gemini_disable_thinking,
                json_mode=True,
            )
        except ac.BudgetCapReached:
            hit_cap.set()
            return
        except ac.APICallError as exc:
            with ckpt_lock:
                errors.append(f"{rid}: {exc}")
            return

        payload, parse_mode = _extract_json_with_meta(res["text"])
        rec = {
            "run_id": rid,
            "track": p_row["track"],
            "arm": p_row["arm"],
            "stage": stage_label,
            "prompt_sha256": p_row["prompt_sha256"],
            "raw_text": res["text"],
            "parse_mode": parse_mode,
            "parsed_ok": payload is not None,
            "prompt_tokens": res["prompt_tokens"],
            "completion_tokens": res["completion_tokens"],
            "reasoning_tokens": res["reasoning_tokens"],
            "cost_usd_exact": res["cost_usd_exact"],
            "latency_ms": res["latency_ms"],
        }
        with ckpt_lock:
            ac.append_jsonl_row(raw_ckpt_path, rec)
            existing[rid] = rec

    if todo:
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            futs = [pool.submit(worker, p) for p in todo]
            for fut in as_completed(futs):
                fut.result()

    if errors:
        err_path = raw_ckpt_path.parent / f"{stage_label}_api_errors.jsonl"
        for e in errors:
            ac.append_jsonl_row(err_path, {"stage": stage_label, "error": e})

    ordered = [existing[p["run_id"]] for p in prompts if p["run_id"] in existing]
    return ordered, hit_cap.is_set()


def run_single_model(
    *,
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gemini_disable_thinking: bool,
    plan_path: Path,
    out_dir: Path,
    pack_name: str,
    max_workers: int,
    run_score: bool = True,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    s1_prompts_path = out_dir / "s1_prompts.jsonl"
    s1_raw_path = out_dir / "s1_responses_raw.jsonl"
    s1_harness_path = out_dir / "s1_responses_harness.jsonl"
    s2_prompts_path = out_dir / "s2_prompts.jsonl"
    s1_state_path = out_dir / "s1_state.jsonl"
    s2_raw_path = out_dir / "s2_responses_raw.jsonl"
    s2_harness_path = out_dir / "s2_responses_harness.jsonl"
    parse_failures_path = out_dir / "parse_failures.jsonl"
    ledger_path = out_dir / "ledger_v2.jsonl"
    score_path = out_dir / "score_report.json"

    _run_subprocess([
        sys.executable, "-B", "-O", str(HARNESS_PY),
        "--mode", "queue", "export-stage1",
        "--plan", str(plan_path),
        "--out", str(s1_prompts_path),
    ])
    s1_prompts = _read_jsonl(s1_prompts_path)

    s1_raw_rows, s1_cap = _execute_stage(
        client=client,
        provider=provider,
        model=model,
        gemini_disable_thinking=gemini_disable_thinking,
        pack_name=pack_name,
        stage_label="stage1",
        prompts=s1_prompts,
        raw_ckpt_path=s1_raw_path,
        max_workers=max_workers,
    )

    s1_valid_rows: list[dict[str, Any]] = []
    parse_failures: list[dict[str, Any]] = []
    s1_parse_modes: dict[str, int] = {}
    for row in s1_raw_rows:
        pm = row.get("parse_mode", "parse_error")
        s1_parse_modes[pm] = s1_parse_modes.get(pm, 0) + 1
        payload, _ = _extract_json_with_meta(row["raw_text"])
        if payload is None:
            parse_failures.append({"stage": "stage1", "run_id": row["run_id"], "reason": "json_parse_error"})
            continue
        ok, reason = _validate_stage1_payload(payload)
        if not ok:
            parse_failures.append({"stage": "stage1", "run_id": row["run_id"], "reason": reason})
            continue
        s1_valid_rows.append({
            "run_id": row["run_id"],
            "prompt_sha256": row["prompt_sha256"],
            "response_json": payload,
        })
    _write_jsonl(s1_harness_path, s1_valid_rows)

    if s1_valid_rows:
        _run_subprocess([
            sys.executable, "-B", "-O", str(HARNESS_PY),
            "--mode", "queue", "advance-stage2",
            "--plan", str(plan_path),
            "--stage1-prompts", str(s1_prompts_path),
            "--stage1-responses", str(s1_harness_path),
            "--out", str(s2_prompts_path),
            "--stage1-state", str(s1_state_path),
        ])
        s2_prompts = _read_jsonl(s2_prompts_path)
    else:
        s2_prompts = []

    s2_raw_rows, s2_cap = _execute_stage(
        client=client,
        provider=provider,
        model=model,
        gemini_disable_thinking=gemini_disable_thinking,
        pack_name=pack_name,
        stage_label="stage2",
        prompts=s2_prompts,
        raw_ckpt_path=s2_raw_path,
        max_workers=max_workers,
    )

    s2_valid_rows: list[dict[str, Any]] = []
    s2_parse_modes: dict[str, int] = {}
    for row in s2_raw_rows:
        pm = row.get("parse_mode", "parse_error")
        s2_parse_modes[pm] = s2_parse_modes.get(pm, 0) + 1
        payload, _ = _extract_json_with_meta(row["raw_text"])
        if payload is None:
            parse_failures.append({"stage": "stage2", "run_id": row["run_id"], "reason": "json_parse_error"})
            continue
        ok, reason = _validate_stage2_payload(payload, row["track"])
        if not ok:
            parse_failures.append({"stage": "stage2", "run_id": row["run_id"], "reason": reason})
            continue
        s2_valid_rows.append({
            "run_id": row["run_id"],
            "prompt_sha256": row["prompt_sha256"],
            "response_json": payload,
        })
    _write_jsonl(s2_harness_path, s2_valid_rows)
    _write_jsonl(parse_failures_path, parse_failures)

    if s2_valid_rows:
        _run_subprocess([
            sys.executable, "-B", "-O", str(HARNESS_PY),
            "--mode", "queue", "finalize",
            "--plan", str(plan_path),
            "--stage1-state", str(s1_state_path),
            "--stage2-prompts", str(s2_prompts_path),
            "--stage2-responses", str(s2_harness_path),
            "--contamination-boundary", "clean_external_api",
            "--model-or-cohort-id", f"{provider}:{model}",
            "--overwrite",
            "--out", str(ledger_path),
        ])
        if run_score:
            score_out = _run_subprocess([
                sys.executable, "-B", "-O", str(SCORE_PY),
                "--ledger", str(ledger_path),
                "--plan", str(plan_path),
            ])
            score_path.write_text(score_out, encoding="utf-8")

    s1_cost = sum((Decimal(r["cost_usd_exact"]) for r in s1_raw_rows), Decimal("0"))
    s2_cost = sum((Decimal(r["cost_usd_exact"]) for r in s2_raw_rows), Decimal("0"))
    return {
        "model_id": f"{provider}:{model}",
        "planned_runs": len(s1_prompts),
        "s1_received": len(s1_raw_rows),
        "s1_valid": len(s1_valid_rows),
        "s1_parse_modes": s1_parse_modes,
        "s2_received": len(s2_raw_rows),
        "s2_valid": len(s2_valid_rows),
        "s2_parse_modes": s2_parse_modes,
        "parse_failures": len(parse_failures),
        "hit_budget_cap": s1_cap or s2_cap,
        "s1_cost_usd": str(s1_cost.quantize(ac.COST_QUANT)),
        "s2_cost_usd": str(s2_cost.quantize(ac.COST_QUANT)),
        "total_cost_usd": str((s1_cost + s2_cost).quantize(ac.COST_QUANT)),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Pack A (Q14-GENESIS-V2) on live external LLMs.")
    parser.add_argument("--mode", required=True, choices=("calibrate", "stratified", "full"))
    parser.add_argument("--plan", type=Path, default=None)
    parser.add_argument("--max-workers", type=int, default=6)
    parser.add_argument("--pack-cap-usd", default="9.00")
    parser.add_argument("--hard-stop-usd", default="18.00")
    parser.add_argument("--pairs-per-track", type=int, default=8,
                        help="For stratified mode: twin pairs per primary/shift split (controls = max(2, n//2)).")
    parser.add_argument("--online-pairs", type=int, default=12)
    args = parser.parse_args()

    client = ac.BudgetedAPIClient(
        cost_ledger_path=SUITE_DIR / "cost_ledger.jsonl",
        hard_stop_usd=Decimal(args.hard_stop_usd),
        pack_caps_usd={"pack_a": Decimal(args.pack_cap_usd), "pack_a_cal": Decimal("1.00")},
    )

    if args.mode == "calibrate":
        plan_path = PACK_A_DIR / "calibration_plan_v2.json"
        _build_calibration_plan(plan_path)
        run_root = PACK_A_DIR / "calibration"
        pack_name = "pack_a_cal"
        run_score = False
    elif args.mode == "stratified":
        plan_path = args.plan or (PACK_A_DIR / "stratified_plan_v2.json")
        if not plan_path.exists():
            n = args.pairs_per_track
            nc = max(2, n // 2)
            _build_subset_plan_from_full(
                plan_path,
                pair_counts={
                    (gen.TRACK_A, "primary", False): n,
                    (gen.TRACK_A, "shift", False): n,
                    (gen.TRACK_A, "control", True): nc,
                    (gen.TRACK_B, "primary", False): n,
                    (gen.TRACK_B, "shift", False): n,
                    (gen.TRACK_B, "control", True): nc,
                    (gen.TRACK_B_ONLINE, "online", False): args.online_pairs,
                },
                seed_tag="Q14-V2-STRATIFIED-EXT-20261222",
            )
        run_root = PACK_A_DIR / "results"
        pack_name = "pack_a"
        run_score = True
    else:
        plan_path = FULL_PLAN_JSON
        run_root = PACK_A_DIR / "results"
        pack_name = "pack_a"
        run_score = True

    summaries = []
    for provider, model, gdt in DEFAULT_MODELS:
        out_dir = run_root / _model_slug(provider, model)
        print(f"[PACK-A {args.mode}] starting {provider}:{model} -> {out_dir}", flush=True)
        sm = run_single_model(
            client=client,
            provider=provider,
            model=model,
            gemini_disable_thinking=gdt,
            plan_path=plan_path,
            out_dir=out_dir,
            pack_name=pack_name,
            max_workers=args.max_workers,
            run_score=run_score,
        )
        summaries.append(sm)
        print(json.dumps(sm, sort_keys=True), flush=True)

    summary_obj = {
        "mode": args.mode,
        "plan_path": str(plan_path),
        "models": summaries,
        "cost_summary": client.summarize_costs(),
    }
    (run_root / f"summary_{args.mode}.json").write_text(
        json.dumps(summary_obj, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary_obj["cost_summary"], indent=2, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
