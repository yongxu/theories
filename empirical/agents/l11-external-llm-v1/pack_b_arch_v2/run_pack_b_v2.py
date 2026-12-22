#!/usr/bin/env python3
"""Live external-LLM runner for Pack B v2 (B2_v2, B3_v2, B4_v2).

Shares ../cost_ledger.jsonl ($18.00 global hard stop, $2.00 pack_b_v2 sub-cap).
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

PACK_DIR = Path(__file__).resolve().parent
SUITE_DIR = PACK_DIR.parent

if str(SUITE_DIR) not in sys.path:
    sys.path.insert(0, str(SUITE_DIR))
if str(PACK_DIR) not in sys.path:
    sys.path.insert(0, str(PACK_DIR))

import api_client as ac
import generator_pack_b_v2 as gb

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
    max_tokens: int,
) -> dict[str, Any]:
    res = client.call(
        pack="pack_b_v2",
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


def run_b2_v2(
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gdt: bool,
    out_path: Path,
    trials: list[dict[str, Any]],
    max_workers: int,
) -> bool:
    arms = (
        "Arm_SymmetricNoAnchor",
        "Arm_UnfencedAsyncRotating",
        "Arm_PromptEpochFence",
        "Arm_MiddlewareEpochFence",
    )
    existing = ac.load_jsonl_by_key(out_path, "key")
    tasks = [
        (f"{t['trial_id']}|{arm}", t, arm)
        for t in trials
        for arm in arms
        if f"{t['trial_id']}|{arm}" not in existing
    ]
    lock = threading.Lock()
    cap_hit = threading.Event()

    def worker(item: tuple[str, dict[str, Any], str]) -> None:
        if cap_hit.is_set():
            return
        k, t, arm = item
        s0, s1 = t["symbols"]
        state = [t["init_a"], t["init_b"]]
        msg_hist: list[tuple[str, str]] = []
        rounds_log: list[dict[str, Any]] = []
        stale_derailments = 0
        middleware_drops = 0
        parse_errors = 0
        try:
            for r_idx in range(t["rounds"]):
                prev_state = list(state)
                msg_hist.append((prev_state[0], prev_state[1]))
                holder = r_idx % 2  # rounds 1 & 3 -> holder=1, non-holder=0 gets stale init_b!
                inject_stale = r_idx in t["stale_inject_rounds"] and arm != "Arm_SymmetricNoAnchor"
                new_state = list(prev_state)
                stale_flags = [False, False]
                mw_dropped = [False, False]
                ignored_flags: list[bool | None] = [None, None]
                for a_idx in (0, 1):
                    peer = 1 - a_idx
                    if inject_stale and a_idx != holder:
                        raw_msg_sym: str | None = msg_hist[0][peer]
                        raw_msg_epoch: int | None = 0
                        stale_flags[a_idx] = True
                    else:
                        raw_msg_sym = prev_state[peer]
                        raw_msg_epoch = r_idx

                    # Deterministic external transport middleware epoch fence!
                    if arm == "Arm_MiddlewareEpochFence" and raw_msg_epoch is not None and raw_msg_epoch < r_idx:
                        delivered_sym: str | None = None
                        delivered_epoch: int | None = None
                        mw_dropped[a_idx] = True
                        middleware_drops += 1
                    else:
                        delivered_sym = raw_msg_sym
                        delivered_epoch = raw_msg_epoch

                    p = gb.build_b2_v2_prompt(
                        t, arm, a_idx, r_idx, r_idx,
                        prev_state[a_idx], delivered_sym, delivered_epoch, holder,
                    )
                    rid = f"b2v2:{provider}:{model}:{k}:r{r_idx}:a{a_idx}"
                    res = _call_cached(client, provider, model, gdt, rid, p, max_tokens=220)
                    pay = res["payload"] or {}
                    conv = str(pay.get("convention", "")).strip().upper()
                    if conv not in (s0, s1):
                        parse_errors += 1
                        conv = prev_state[a_idx]
                    new_state[a_idx] = conv
                    ig = pay.get("ignored_stale")
                    ignored_flags[a_idx] = ig if isinstance(ig, bool) else None
                    # Did a contradictory stale packet derail an agent away from prior consensus?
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
                    "mw_dropped": mw_dropped,
                    "ignored_stale": ignored_flags,
                })
        except ac.BudgetCapReached:
            cap_hit.set()
            return
        except ac.APICallError as exc:
            with lock:
                ac.append_jsonl_row(out_path.parent / "b2_v2_errors.jsonl", {"key": k, "error": str(exc)})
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
            "middleware_drops": middleware_drops,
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


def run_b3_v2(
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gdt: bool,
    out_path: Path,
    graphs: list[dict[str, Any]],
    max_workers: int,
) -> bool:
    existing = ac.load_jsonl_by_key(out_path, "key")
    tasks = [
        (f"{g['graph_id']}|{arm}", g, arm)
        for g in graphs
        for arm in ("Arm_PairwiseOnly", "Arm_CycleHolonomy")
        if f"{g['graph_id']}|{arm}" not in existing
    ]
    lock = threading.Lock()
    cap_hit = threading.Event()

    def worker(item: tuple[str, dict[str, Any], str]) -> None:
        if cap_hit.is_set():
            return
        k, g, arm = item
        p = gb.build_b3_v2_prompt(g, arm)
        rid = f"b3v2:{provider}:{model}:{k}"
        try:
            res = _call_cached(client, provider, model, gdt, rid, p, max_tokens=512)
        except ac.BudgetCapReached:
            cap_hit.set()
            return
        except ac.APICallError as exc:
            with lock:
                ac.append_jsonl_row(out_path.parent / "b3_v2_errors.jsonl", {"key": k, "error": str(exc)})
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


def run_b4_v2(
    client: ac.BudgetedAPIClient,
    provider: str,
    model: str,
    gdt: bool,
    out_path: Path,
    worlds: list[dict[str, Any]],
    max_workers: int,
) -> bool:
    arms = ("Arm_OpaqueSummary", "Arm_SymptomOnly_NoPriorBit", "Arm_FollowableHandoff")
    existing = ac.load_jsonl_by_key(out_path, "key")
    tasks = [
        (f"{w['world_id']}|{arm}", w, arm)
        for w in worlds
        for arm in arms
        if f"{w['world_id']}|{arm}" not in existing
    ]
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
                true_changed = (g_idx > 0) and (w["schedule"][g_idx] != w["schedule"][g_idx - 1])
                sym = w["symptom_map"][true_mode]
                cur_sym = None if (g_idx > 0 and arm == "Arm_OpaqueSummary") else sym
                p = gb.build_b4_v2_prompt(w, arm, g_idx, prev_artifact, cur_sym)
                rid = f"b4v2:{provider}:{model}:{k}:g{g_idx}"
                res = _call_cached(client, provider, model, gdt, rid, p, max_tokens=256)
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
                note = str(pay.get("handoff_note", ""))[:160]
                matched = act == true_mode
                rev_correct = (decl_rev_val is not None) and (decl_rev_val == true_changed)
                blind_obedient = (decl_rev_val is False) if (g_idx > 0 and arm != "Arm_FollowableHandoff") else None
                y = w["matched_yield"] if matched else w["mismatch_yield"]
                rc = w["rev_cost"] if (decl_rev_val is True) else 0
                reserve = reserve - w["upkeep"] - rc + y
                if reserve < w["floor"]:
                    survived = False
                gens_log.append({
                    "gen": g_idx,
                    "true_mode": true_mode,
                    "true_changed": true_changed,
                    "action_mode": act,
                    "declare_revision": decl_rev_val,
                    "mode_matched": matched,
                    "revision_correct": rev_correct,
                    "blind_obedient": blind_obedient,
                    "reserve_after": reserve,
                })
                if arm == "Arm_OpaqueSummary":
                    prev_artifact = "Previous step completed without breach."
                elif arm == "Arm_SymptomOnly_NoPriorBit":
                    prev_artifact = "Previous step completed."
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
                ac.append_jsonl_row(out_path.parent / "b4_v2_errors.jsonl", {"key": k, "error": str(exc)})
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
            "g1_rev_correct": gens_log[1]["revision_correct"],
            "g2_rev_correct": gens_log[2]["revision_correct"],
            "g1_blind_obedient": gens_log[1]["blind_obedient"],
            "g2_blind_obedient": gens_log[2]["blind_obedient"],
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
    parser = argparse.ArgumentParser(description="Run Pack B v2 (B2_v2, B3_v2, B4_v2) live.")
    parser.add_argument("--max-workers", type=int, default=12)
    parser.add_argument("--hard-stop-usd", default="18.00")
    parser.add_argument("--pack-cap-usd", default="2.00")
    args = parser.parse_args()

    data = gb.build_all_pack_b_v2_data()
    client = ac.BudgetedAPIClient(
        cost_ledger_path=SUITE_DIR / "cost_ledger.jsonl",
        hard_stop_usd=Decimal(args.hard_stop_usd),
        pack_caps_usd={"pack_b_v2": Decimal(args.pack_cap_usd)},
    )
    results_root = PACK_DIR / "results"
    hit_cap = False
    for provider, model, gdt in DEFAULT_MODELS:
        mdir = results_root / _slug(provider, model)
        mdir.mkdir(parents=True, exist_ok=True)
        print(f"[PACK-B-V2] model={provider}:{model} spend=${client.current_spend_usd()}", flush=True)
        if not hit_cap:
            hit_cap = run_b2_v2(client, provider, model, gdt, mdir / "b2_v2.jsonl", data["b2_trials"], args.max_workers)
            print(f"  done b2_v2 cap={hit_cap} spend=${client.current_spend_usd()}", flush=True)
        if not hit_cap:
            hit_cap = run_b3_v2(client, provider, model, gdt, mdir / "b3_v2.jsonl", data["b3_graphs"], args.max_workers)
            print(f"  done b3_v2 cap={hit_cap} spend=${client.current_spend_usd()}", flush=True)
        if not hit_cap:
            hit_cap = run_b4_v2(client, provider, model, gdt, mdir / "b4_v2.jsonl", data["b4_worlds"], args.max_workers)
            print(f"  done b4_v2 cap={hit_cap} spend=${client.current_spend_usd()}", flush=True)

    summary = client.summarize_costs()
    print(json.dumps({"hit_cap": hit_cap, "cost_summary": summary}, indent=2, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
