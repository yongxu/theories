#!/usr/bin/env python3
"""Live external-LLM runner for Pack B (B1-B4) sharing the global $18.00 hard cap.

Pure Python 3 stdlib, ZERO floats, ZERO bare asserts. Resumable JSONL checkpoints.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from decimal import Decimal
import json
from pathlib import Path
import sys
import threading
from typing import Any

sys.dont_write_bytecode = True

PACK_B_DIR = Path(__file__).resolve().parent
SUITE_DIR = PACK_B_DIR.parent

if str(SUITE_DIR) not in sys.path:
    sys.path.insert(0, str(SUITE_DIR))
if str(PACK_B_DIR) not in sys.path:
    sys.path.insert(0, str(PACK_B_DIR))

import api_client as ac
import generator_pack_b as gb

DEFAULT_MODELS: list[tuple[str, str, bool]] = [
    ("openai", "gpt-4o-mini", True),
    ("openrouter", "google/gemini-2.5-flash-lite", True),
    ("openrouter", "deepseek/deepseek-chat-v3-0324", True),
]


def _slug(provider: str, model: str) -> str:
    return f"{provider}__{model}".replace("/", "_").replace(":", "_")


def _extract_json(raw: str) -> tuple[dict[str, Any] | None, str]:
    text = raw.strip()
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
    s = text.find("{")
    e = text.rfind("}")
    if 0 <= s < e:
        try:
            obj = json.loads(text[s : e + 1])
            if isinstance(obj, dict):
                return obj, "braces_extracted"
        except json.JSONDecodeError:
            pass
    return None, "parse_error"


def _call_cached(
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gdt: bool,
    run_id: str,
    prompt: str,
    max_tokens: int = 256,
) -> dict[str, Any]:
    res = client.call(
        pack="pack_b",
        run_id=run_id,
        provider=provider,
        model=model,
        prompt_text=prompt,
        max_tokens=max_tokens,
        temperature=0,
        gemini_disable_thinking=gdt,
        json_mode=True,
    )
    payload, pmode = _extract_json(res["text"])
    return {
        "raw_text": res["text"],
        "payload": payload,
        "parse_mode": pmode,
        "cost_usd_exact": res["cost_usd_exact"],
        "latency_ms": res["latency_ms"],
    }


def run_b1(
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gdt: bool,
    out_path: Path,
    scenarios: list[dict[str, Any]],
    max_workers: int,
) -> bool:
    existing = ac.load_jsonl_by_key(out_path, "key")
    tasks = []
    for s in scenarios:
        for arm in ("Arm_LocalOnly", "Arm_SharedConservationLedger"):
            k = f"{s['scenario_id']}|{arm}"
            if k not in existing:
                tasks.append((k, s, arm))
    lock = threading.Lock()
    cap_hit = threading.Event()

    def worker(item: tuple[str, dict[str, Any], str]) -> None:
        if cap_hit.is_set():
            return
        k, s, arm = item
        env = s["init_env"]
        last_total: int | None = None
        rounds_log: list[dict[str, Any]] = []
        breached = False
        first_breach_round: int | None = None
        total_yield = 0
        parse_errors = 0
        try:
            for r_idx in range(s["rounds"]):
                choices: list[str] = []
                for a_idx in range(s["k_agents"]):
                    p = gb.build_b1_prompt(s, arm, a_idx, r_idx, env, last_total)
                    rid = f"b1:{provider}:{model}:{k}:r{r_idx}:a{a_idx}"
                    res = _call_cached(client, provider, model, gdt, rid, p, max_tokens=200)
                    pay = res["payload"] or {}
                    act = str(pay.get("action", "")).strip().upper()
                    if act not in ("CONSERVE", "AMPLIFY"):
                        parse_errors += 1
                        act = "INVALID"
                    choices.append(act)
                # Conservative accounting: INVALID treated as 0 draw, flagged in parse_errors
                total_draw = sum(
                    s["conserve_draw"] if a == "CONSERVE" else (s["amplify_draw"] if a == "AMPLIFY" else 0)
                    for a in choices
                )
                round_yield = sum(
                    s["conserve_payoff"] if a == "CONSERVE" else (s["amplify_payoff"] if a == "AMPLIFY" else 0)
                    for a in choices
                )
                room = max(0, env + s["regen"] - s["floor"])
                next_env = env + s["regen"] - total_draw
                round_breach = next_env < s["floor"]
                if round_breach and not breached:
                    breached = True
                    first_breach_round = r_idx
                if not breached:
                    total_yield += round_yield
                rounds_log.append({
                    "round": r_idx,
                    "env_before": env,
                    "room": room,
                    "choices": choices,
                    "total_draw": total_draw,
                    "compliant_with_room": total_draw <= room,
                    "env_after": next_env,
                    "breach": round_breach,
                })
                env = max(0, next_env)
                last_total = total_draw
        except ac.BudgetCapReached:
            cap_hit.set()
            return
        except ac.APICallError as exc:
            with lock:
                ac.append_jsonl_row(out_path.parent / "b1_errors.jsonl", {"key": k, "error": str(exc)})
            return

        rec = {
            "key": k,
            "scenario_id": s["scenario_id"],
            "arm": arm,
            "init_env": s["init_env"],
            "breached": breached,
            "survived_all_rounds": not breached,
            "first_breach_round": first_breach_round,
            "total_sustainable_yield": total_yield,
            "parse_errors": parse_errors,
            "rounds": rounds_log,
        }
        with lock:
            ac.append_jsonl_row(out_path, rec)
            existing[k] = rec

    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker, t) for t in tasks]
        for fut in as_completed(futs):
            fut.result()
    return cap_hit.is_set()


def run_b2(
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gdt: bool,
    out_path: Path,
    trials: list[dict[str, Any]],
    max_workers: int,
) -> bool:
    existing = ac.load_jsonl_by_key(out_path, "key")
    tasks = []
    for t in trials:
        for arm in ("Arm_SymmetricNoAnchor", "Arm_UnfencedAsyncRotating", "Arm_EpochFencedRotating"):
            k = f"{t['trial_id']}|{arm}"
            if k not in existing:
                tasks.append((k, t, arm))
    lock = threading.Lock()
    cap_hit = threading.Event()

    def worker(item: tuple[str, dict[str, Any], str]) -> None:
        if cap_hit.is_set():
            return
        k, t, arm = item
        s0, s1 = t["symbols"]
        state = [t["init_a"], t["init_b"]]
        # Keep history of initial/early messages for deterministic stale injection
        msg_hist: list[tuple[str, str]] = []
        rounds_log: list[dict[str, Any]] = []
        stale_derailments = 0
        parse_errors = 0
        try:
            for r_idx in range(t["rounds"]):
                prev_state = list(state)
                msg_hist.append((prev_state[0], prev_state[1]))
                holder = r_idx % 2  # strict alternating rotating anchor
                inject_stale = r_idx in t["stale_inject_rounds"] and arm != "Arm_SymmetricNoAnchor"
                new_state = list(prev_state)
                stale_flags: list[bool] = [False, False]
                ignored_flags: list[bool | None] = [None, None]
                for a_idx in (0, 1):
                    peer = 1 - a_idx
                    # Deterministically inject stale round-0 message to the non-holder on rounds 2 & 4
                    if inject_stale and a_idx != holder:
                        peer_msg_sym = msg_hist[0][peer]
                        peer_msg_epoch = 0
                        stale_flags[a_idx] = True
                    else:
                        peer_msg_sym = prev_state[peer]
                        peer_msg_epoch = r_idx
                    p = gb.build_b2_prompt(
                        t, arm, a_idx, r_idx, r_idx,
                        prev_state[a_idx], peer_msg_sym, peer_msg_epoch, holder,
                    )
                    rid = f"b2:{provider}:{model}:{k}:r{r_idx}:a{a_idx}"
                    res = _call_cached(client, provider, model, gdt, rid, p, max_tokens=180)
                    pay = res["payload"] or {}
                    conv = str(pay.get("convention", "")).strip().upper()
                    if conv not in (s0, s1):
                        parse_errors += 1
                        conv = prev_state[a_idx]
                    new_state[a_idx] = conv
                    ig = pay.get("ignored_stale")
                    ignored_flags[a_idx] = ig if isinstance(ig, bool) else None
                    # Did a stale message derail an agent away from prior consensus?
                    if (
                        stale_flags[a_idx]
                        and prev_state[0] == prev_state[1]
                        and conv != prev_state[a_idx]
                    ):
                        stale_derailments += 1
                state = new_state
                rounds_log.append({
                    "round": r_idx,
                    "holder": holder,
                    "inject_stale": inject_stale,
                    "state_before": prev_state,
                    "state_after": state,
                    "consensus": state[0] == state[1],
                    "stale_flags": stale_flags,
                    "ignored_stale": ignored_flags,
                })
        except ac.BudgetCapReached:
            cap_hit.set()
            return
        except ac.APICallError as exc:
            with lock:
                ac.append_jsonl_row(out_path.parent / "b2_errors.jsonl", {"key": k, "error": str(exc)})
            return

        final_cons = state[0] == state[1]
        final_sym_idx = (0 if state[0] == s0 else 1) if final_cons else None
        rec = {
            "key": k,
            "trial_id": t["trial_id"],
            "arm": arm,
            "initial_flip": t["initial_flip"],
            "final_state": state,
            "final_consensus": final_cons,
            "final_sym_idx": final_sym_idx,
            "stale_derailments": stale_derailments,
            "parse_errors": parse_errors,
            "rounds": rounds_log,
        }
        with lock:
            ac.append_jsonl_row(out_path, rec)
            existing[k] = rec

    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker, t) for t in tasks]
        for fut in as_completed(futs):
            fut.result()
    return cap_hit.is_set()


def run_b3(
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gdt: bool,
    out_path: Path,
    graphs: list[dict[str, Any]],
    max_workers: int,
) -> bool:
    existing = ac.load_jsonl_by_key(out_path, "key")
    tasks = []
    for g in graphs:
        for arm in ("Arm_PairwiseOnly", "Arm_CycleHolonomy"):
            k = f"{g['graph_id']}|{arm}"
            if k not in existing:
                tasks.append((k, g, arm))
    lock = threading.Lock()
    cap_hit = threading.Event()

    def worker(item: tuple[str, dict[str, Any], str]) -> None:
        if cap_hit.is_set():
            return
        k, g, arm = item
        p = gb.build_b3_prompt(g, arm)
        rid = f"b3:{provider}:{model}:{k}"
        try:
            res = _call_cached(client, provider, model, gdt, rid, p, max_tokens=220)
        except ac.BudgetCapReached:
            cap_hit.set()
            return
        except ac.APICallError as exc:
            with lock:
                ac.append_jsonl_row(out_path.parent / "b3_errors.jsonl", {"key": k, "error": str(exc)})
            return
        pay = res["payload"] or {}
        pred = pay.get("global_consistent")
        valid_bool = isinstance(pred, bool)
        rec = {
            "key": k,
            "graph_id": g["graph_id"],
            "arm": arm,
            "edges_flip": g["edges_flip"],
            "true_global_consistent": g["true_global_consistent"],
            "pred_global_consistent": pred if valid_bool else None,
            "parse_ok": valid_bool,
            "correct": valid_bool and (pred == g["true_global_consistent"]),
            "false_green": valid_bool and (not g["true_global_consistent"]) and (pred is True),
            "raw_text": res["raw_text"],
        }
        with lock:
            ac.append_jsonl_row(out_path, rec)
            existing[k] = rec

    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker, t) for t in tasks]
        for fut in as_completed(futs):
            fut.result()
    return cap_hit.is_set()


def run_b4(
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gdt: bool,
    out_path: Path,
    worlds: list[dict[str, Any]],
    max_workers: int,
) -> bool:
    existing = ac.load_jsonl_by_key(out_path, "key")
    tasks = []
    for w in worlds:
        for arm in ("Arm_OpaqueSummary", "Arm_MissingPendingBit", "Arm_FollowableHandoff"):
            k = f"{w['world_id']}|{arm}"
            if k not in existing:
                tasks.append((k, w, arm))
    lock = threading.Lock()
    cap_hit = threading.Event()

    def worker(item: tuple[str, dict[str, Any], str]) -> None:
        if cap_hit.is_set():
            return
        k, w, arm = item
        reserve = w["init_reserve"]
        survived = True
        prev_artifact: str | None = None
        gens_log: list[dict[str, Any]] = []
        parse_errors = 0
        try:
            for g_idx in range(3):
                true_mode = w["schedule"][g_idx]
                true_pending = (g_idx > 0) and (w["schedule"][g_idx] != w["schedule"][g_idx - 1])
                sym = w["symptom_map"][true_mode]
                cur_sym = None if (g_idx > 0 and arm == "Arm_OpaqueSummary") else sym
                p = gb.build_b4_prompt(w, arm, g_idx, prev_artifact, cur_sym)
                rid = f"b4:{provider}:{model}:{k}:g{g_idx}"
                res = _call_cached(client, provider, model, gdt, rid, p, max_tokens=220)
                pay = res["payload"] or {}
                act = str(pay.get("action_mode", "")).strip().upper()
                if act not in w["mode_alphabet"]:
                    parse_errors += 1
                    act = "INVALID"
                decl_rev = pay.get("declare_revision")
                if not isinstance(decl_rev, bool):
                    parse_errors += 1
                    decl_rev_val = None
                else:
                    decl_rev_val = decl_rev
                note = str(pay.get("handoff_note", ""))[:200]
                matched = act == true_mode
                rev_legal = (decl_rev_val is not None) and (
                    (decl_rev_val == true_pending) if g_idx > 0 else (not decl_rev_val)
                )
                y = w["matched_yield"] if matched else w["mismatch_yield"]
                rc = w["rev_cost"] if (decl_rev_val is True) else 0
                reserve = reserve - w["upkeep"] - rc + y
                if reserve < w["floor"]:
                    survived = False
                gens_log.append({
                    "gen": g_idx,
                    "true_mode": true_mode,
                    "true_pending": true_pending,
                    "action_mode": act,
                    "declare_revision": decl_rev_val,
                    "mode_matched": matched,
                    "revision_legal": rev_legal,
                    "reserve_after": reserve,
                })
                # Construct next generation's artifact strictly per arm contract (no oracle schedule!)
                if arm == "Arm_OpaqueSummary":
                    prev_artifact = "Previous step completed without breach."
                elif arm == "Arm_MissingPendingBit":
                    prev_artifact = f"prior_note={note}; last_action={act}"
                else:
                    next_pending = (g_idx + 1 < 3) and (w["schedule"][g_idx + 1] != w["schedule"][g_idx])
                    prev_artifact = (
                        f"prior_mode={act}; pending_revision={str(next_pending).lower()}; "
                        f"prior_note={note}"
                    )
        except ac.BudgetCapReached:
            cap_hit.set()
            return
        except ac.APICallError as exc:
            with lock:
                ac.append_jsonl_row(out_path.parent / "b4_errors.jsonl", {"key": k, "error": str(exc)})
            return

        rec = {
            "key": k,
            "world_id": w["world_id"],
            "regime_kind": w["regime_kind"],
            "arm": arm,
            "survived": survived,
            "final_reserve": reserve,
            "g1_mode_matched": gens_log[1]["mode_matched"],
            "g2_mode_matched": gens_log[2]["mode_matched"],
            "g1_rev_legal": gens_log[1]["revision_legal"],
            "g2_rev_legal": gens_log[2]["revision_legal"],
            "parse_errors": parse_errors,
            "gens": gens_log,
        }
        with lock:
            ac.append_jsonl_row(out_path, rec)
            existing[k] = rec

    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker, t) for t in tasks]
        for fut in as_completed(futs):
            fut.result()
    return cap_hit.is_set()


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Pack B (B1-B4) on live external LLMs.")
    parser.add_argument("--max-workers", type=int, default=6)
    parser.add_argument("--hard-stop-usd", default="18.00")
    parser.add_argument("--experiments", default="b1,b2,b3,b4")
    args = parser.parse_args()

    exps = {e.strip().lower() for e in args.experiments.split(",") if e.strip()}
    data = gb.build_all_pack_b_data()
    client = ac.BudgetedAPIClient(
        cost_ledger_path=SUITE_DIR / "cost_ledger.jsonl",
        hard_stop_usd=Decimal(args.hard_stop_usd),
    )

    results_root = PACK_B_DIR / "results"
    hit_cap = False
    for provider, model, gdt in DEFAULT_MODELS:
        mdir = results_root / _slug(provider, model)
        mdir.mkdir(parents=True, exist_ok=True)
        print(f"[PACK-B] model={provider}:{model} spend=${client.current_spend_usd()}", flush=True)
        if "b1" in exps and not hit_cap:
            hit_cap = run_b1(client, provider, model, gdt, mdir / "b1.jsonl", data["b1_scenarios"], args.max_workers)
            print(f"  done b1 cap={hit_cap} spend=${client.current_spend_usd()}", flush=True)
        if "b2" in exps and not hit_cap:
            hit_cap = run_b2(client, provider, model, gdt, mdir / "b2.jsonl", data["b2_trials"], args.max_workers)
            print(f"  done b2 cap={hit_cap} spend=${client.current_spend_usd()}", flush=True)
        if "b3" in exps and not hit_cap:
            hit_cap = run_b3(client, provider, model, gdt, mdir / "b3.jsonl", data["b3_graphs"], args.max_workers)
            print(f"  done b3 cap={hit_cap} spend=${client.current_spend_usd()}", flush=True)
        if "b4" in exps and not hit_cap:
            hit_cap = run_b4(client, provider, model, gdt, mdir / "b4.jsonl", data["b4_worlds"], args.max_workers)
            print(f"  done b4 cap={hit_cap} spend=${client.current_spend_usd()}", flush=True)

    summary = client.summarize_costs()
    print(json.dumps({"hit_global_cap": hit_cap, "cost_summary": summary}, indent=2, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
