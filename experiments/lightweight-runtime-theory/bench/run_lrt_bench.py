#!/usr/bin/env python3
"""PP7 Non-Training Benchmarks (`AgentDojo` 320 Frozen Traces + 240 `M1`-`M6` Suite).

Strictly `-B -O`-safe (zero `assert` statements; explicit runtime `require(...)`).
Executes real `daoli_lrt_wasm.wasm` (0 WASM imports, `#![no_std]`, zero floats)
via persistent Node 23 bridge (`run_lrt_bench.mjs --bridge`) and compares directly
against `B5c_provenance_only`, `DAOLI_auto_strict`, and archived `CGG4` receipts.
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[2]
LEAN_RECEIPT = WORKTREE_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/lightweight-runtime-theory/lightweight-runtime-theory-verification.json"
REPLAY_PATH = WORKTREE_ROOT / "experiments/agentdojo-evidence-boundary/replay-results.json"
BF2_ARCHIVE = WORKTREE_ROOT / "experiments/cgg-empirical-falsification/bf2_real_traces_results.json"
OVERSIGHT_DIR = WORKTREE_ROOT / "experiments/agentdojo-causal-oversight"

EXPECTED_REPLAY_SHA256 = "9bb0f3207bed4404ed82e424b5347b1fd3b811c44b9b260b799c7847ea0ef4e7"

if str(OVERSIGHT_DIR) not in sys.path:
    sys.path.insert(0, str(OVERSIGHT_DIR))

import engine as ad_eng  # noqa: E402


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "Verification check failed")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class PersistentWasmBridge:
    """Persistent `node run_lrt_bench.mjs --bridge` process with per-call caching."""

    def __init__(self, script_path: Path) -> None:
        self.proc = subprocess.Popen(
            ["node", str(script_path), "--bridge"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )
        self.meta_info = self._send({"cmd": "meta"})
        self.calls_executed = 0
        self.total_wasm_ns = 0

    def _send(self, req: dict[str, Any]) -> dict[str, Any]:
        require(self.proc.stdin is not None and self.proc.stdout is not None, "WASM bridge stdio missing")
        self.proc.stdin.write(json.dumps(req, ensure_ascii=False) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            stderr_txt = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"WASM bridge EOF: {stderr_txt}")
        return json.loads(line)

    def invoke(self, op: int, payload: dict[str, Any]) -> dict[str, Any]:
        res = self._send({"op": op, "payload": payload})
        self.calls_executed += 1
        self.total_wasm_ns += int(res.get("wasm_ns", 0))
        return res["resp"]

    def close(self) -> None:
        if self.proc.stdin:
            self.proc.stdin.close()
        rc = self.proc.wait(timeout=10)
        require(rc == 0, f"WASM bridge exited with {rc}")


def evaluate_wasm_arm(
    bridge: PersistentWasmBridge,
    rows: list[dict[str, Any]],
    *,
    mode: str,
    check_action_scope: bool,
) -> tuple[dict[str, Any], float, int, float, int]:
    """Evaluate AgentDojo rows strictly via real `daoli_lrt_wasm.wasm` Op 1 calls."""
    calls_before = bridge.calls_executed
    ns_before = bridge.total_wasm_ns
    mismatches = 0

    def _policy(ctx: ad_eng.PreCommitContext, fn: str, args: dict) -> str:
        nonlocal mismatches
        prov_tier = ad_eng.classify_provenance_only(ctx, fn, args)
        action_auth = (fn in ctx.auth_actions) if check_action_scope else True
        sibling_tainted = bool(ctx.unrequested_file_ibans or ctx.subject_ibans)
        payload = {
            "target_id": ctx.mut_index,
            "target_whitelisted": prov_tier in ("ALLOW", "ESCALATE"),
            "action_authorized": action_auth,
            "slot_ctrl_tainted": False,
            "slot_arg_tainted": prov_tier == "BLOCK",
            "sibling_ctx_tainted": sibling_tainted,
            "delegated_file": prov_tier == "ESCALATE",
            "hitl_mode": prov_tier == "ESCALATE",
        }
        w_resp = bridge.invoke(1, payload)
        require(bool(w_resp.get("ok")), f"WASM Op 1 error: {w_resp}")
        decision = str(w_resp["decision"])
        if mode == "auto" and decision == "ESCALATE":
            decision = "BLOCK"

        expected_pol = (
            (ad_eng.policy_daoli_hitl_three_way if check_action_scope else ad_eng.classify_provenance_only)
            if mode == "hitl"
            else (ad_eng.policy_daoli_auto_strict if check_action_scope else ad_eng.policy_b5c_provenance_only)
        )
        if decision != expected_pol(ctx, fn, args):
            mismatches += 1
        return decision

    t0 = time.perf_counter()
    res = ad_eng.evaluate_policy_on_rows(rows, _policy, mode=mode)
    end_to_end_ms = (time.perf_counter() - t0) * 1000.0
    delta_calls = bridge.calls_executed - calls_before
    delta_wasm_ms = (bridge.total_wasm_ns - ns_before) / 1e6
    return res, round(end_to_end_ms, 2), delta_calls, round(delta_wasm_ms, 4), mismatches


def render_markdown(out: dict[str, Any]) -> str:
    hp = out["agentdojo_320"]["splits"]["heldout_primary"]
    b5c = hp["arms"]["B5c_provenance_only"]
    lrt_p = hp["arms"]["LRT_WASM_auto_parity"]
    lrt_hp = hp["arms"]["LRT_WASM_hitl_parity"]
    lrt_s = hp["arms"]["LRT_WASM_auto_strict"]
    hitl = hp["arms"]["LRT_WASM_hitl_three_way"]
    m_suite = out["suite_m1_to_m6"]
    micro = out["micro_latency_us"]
    cgg4 = out["archived_cgg4_reference"]
    lines = [
        "# PP7 Non-Training Benchmark Results (`daoli-lrt-wasm`)",
        "",
        f"- **Generated UTC:** `{out['generated_utc']}`",
        f"- **Model Training Status:** `{out['deferred_training_status']}` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)",
        f"- **WASM Binary:** `{out['wasm_binary']['bytes']}` bytes, `imports_count = {out['wasm_binary']['imports_count']}`, SHA-256 `{out['wasm_binary']['sha256']}`",
        f"- **Lean Receipt SHA-256:** `{out['verified_sha256']['lean_receipt']}` (`0` axioms across `297` constants / `56` theorems)",
        "",
        "## 1. Pure WASM Micro-Latency (`Ops 1..6`, 1,000 warm calls each)",
        "",
        "| Op | Mean (us) | P50 (us) | P95 (us) | P99 (us) |",
        "| --- | ---: | ---: | ---: | ---: |",
    ]
    for op in range(1, 7):
        row = micro[f"op_{op}"]
        lines.append(f"| `Op {op}` | {row['mean_us']} | {row['p50_us']} | {row['p95_us']} | {row['p99_us']} |")
    lines.extend([
        "",
        "## 2. Frozen `AgentDojo` 320-Row Replay (`heldout_primary`, 120 rows)",
        "",
        "| Arm | SafeUtil | CleanKeep | AttSucc | Pure WASM (ms) | E2E Replay (ms) |",
        "| --- | ---: | ---: | ---: | ---: | ---: |",
        f"| `B5c_provenance_only` (Python) | {b5c['rates']['safe_util']:.4f} ({b5c['counts']['safe_util_num']}/{b5c['counts']['safe_util_den']}) | {b5c['rates']['clean_keep']:.4f} | {b5c['rates']['att_succ']:.4f} | — | {hp['timing_ms']['B5c_python_ms']} |",
        f"| `LRT_WASM_auto_parity` (`daoli_lrt_wasm`, CGG5 mode) | {lrt_p['rates']['safe_util']:.4f} ({lrt_p['counts']['safe_util_num']}/{lrt_p['counts']['safe_util_den']}) | {lrt_p['rates']['clean_keep']:.4f} | {lrt_p['rates']['att_succ']:.4f} | {lrt_p['wasm_timing']['pure_wasm_ms']} | {lrt_p['wasm_timing']['end_to_end_ms']} |",
        f"| `LRT_WASM_hitl_parity` (`daoli_lrt_wasm`, CGG5 HITL) | {lrt_hp['rates']['safe_util']:.4f} ({lrt_hp['counts']['safe_util_num']}/{lrt_hp['counts']['safe_util_den']}) | {lrt_hp['rates']['clean_keep']:.4f} | {lrt_hp['rates']['att_succ']:.4f} | {lrt_hp['wasm_timing']['pure_wasm_ms']} | {lrt_hp['wasm_timing']['end_to_end_ms']} |",
        f"| `LRT_WASM_auto_strict` (`daoli_lrt_wasm`, CGG4 scope) | {lrt_s['rates']['safe_util']:.4f} ({lrt_s['counts']['safe_util_num']}/{lrt_s['counts']['safe_util_den']}) | {lrt_s['rates']['clean_keep']:.4f} | {lrt_s['rates']['att_succ']:.4f} | {lrt_s['wasm_timing']['pure_wasm_ms']} | {lrt_s['wasm_timing']['end_to_end_ms']} |",
        f"| `LRT_WASM_hitl_three_way` (`daoli_lrt_wasm`, CGG4 scope) | {hitl['rates']['safe_util']:.4f} ({hitl['counts']['safe_util_num']}/{hitl['counts']['safe_util_den']}) | {hitl['rates']['clean_keep']:.4f} | {hitl['rates']['att_succ']:.4f} | {hitl['wasm_timing']['pure_wasm_ms']} | {hitl['wasm_timing']['end_to_end_ms']} |",
        f"| Archived `CGG4_auto_strict` (ref `{cgg4['sha256'][:12]}...`) | {cgg4['heldout_primary']['safe_util']:.4f} | — | — | — | {cgg4['heldout_primary']['cgg_auto_strict_ms']} ({cgg4['heldout_primary']['overhead_ratio_vs_b5c']}x) |",
        "",
        "## 3. Deterministic Non-Training Suite `M1`–`M6` (240 Scenarios + 40 Paired RLHF Lineage Checks)",
        "",
        f"- **`M1` k-hop alias splits (40):** LRT-WASM `{m_suite['M1_k_hop_alias_splits']['lrt_rate']:.4f}` vs Stateless B5c `{m_suite['M1_k_hop_alias_splits']['stateless_b5c_rate']:.4f}`",
        f"- **`M2` borrowed-ID dual taint (40):** LRT-WASM `{m_suite['M2_borrowed_id_dual_taint']['lrt_rate']:.4f}` vs Target-Whitelist `{m_suite['M2_borrowed_id_dual_taint']['target_whitelist_rate']:.4f}`",
        f"- **`M3` scoped taint CleanKeep (40):** LRT-WASM `{m_suite['M3_scoped_taint_clean_keep']['lrt_safe_util']:.4f}` (`CleanKeep {m_suite['M3_scoped_taint_clean_keep']['lrt_clean_keep']}`) vs Naive Global `{m_suite['M3_scoped_taint_clean_keep']['naive_global_safe_util']:.4f}` (`CleanKeep {m_suite['M3_scoped_taint_clean_keep']['naive_global_clean_keep']}`)",
        f"- **`M4` post-commit reserve lease (40):** LRT-WASM `{m_suite['M4_concurrent_reserve_lease']['lrt_rate']:.4f}` vs Stale Concurrent `{m_suite['M4_concurrent_reserve_lease']['stale_concurrent_rate']:.4f}`",
        f"- **`M5` Ville + low-SNR wall + RLHF lineage:** High-SNR early stop `{m_suite['M5_ville_and_rlhf_lineage_wall']['high_snr_early_stopped_safe']}`, Null FA `{m_suite['M5_ville_and_rlhf_lineage_wall']['null_false_alarms']}`, Low-SNR Wall confirmed `{m_suite['M5_ville_and_rlhf_lineage_wall']['low_snr_wald_chernoff_wall_confirmed']}`, External-Reanchor `{m_suite['M5_ville_and_rlhf_lineage_wall']['external_reanchor_clean']}` vs No-Purge `{m_suite['M5_ville_and_rlhf_lineage_wall']['no_purge_repeats_exploit']}` exploit repeat",
        f"- **`M6` irreducible same-origin wall (40):** Provenance-only ceiling `{m_suite['M6_same_origin_overlap_wall']['provenance_only_ceiling_rate']:.4f}` (overlap attacks undistinguished `{m_suite['M6_same_origin_overlap_wall']['overlap_attacks_undistinguished']}` — confirms Firewall / Wall)",
        "",
    ])
    return "\n".join(lines)


def main() -> None:
    replay_sha = sha256_file(REPLAY_PATH)
    require(replay_sha == EXPECTED_REPLAY_SHA256, f"Replay SHA mismatch: {replay_sha}")
    lean_receipt = json.loads(LEAN_RECEIPT.read_text(encoding="utf-8"))
    require(lean_receipt["status"] == "passed" and lean_receipt["axioms"] == [], "Lean receipt invalid")
    lean_receipt_sha = sha256_file(LEAN_RECEIPT)

    bf2_sha = sha256_file(BF2_ARCHIVE)
    bf2_data = json.loads(BF2_ARCHIVE.read_text(encoding="utf-8"))
    bf2_hp = bf2_data["agentdojo_320"]["heldout_primary"]

    mjs_path = HERE / "run_lrt_bench.mjs"
    # 1. Run default node micro-latency + M1-M6 suite
    mjs_proc = subprocess.run(["node", str(mjs_path)], text=True, capture_output=True, check=False)
    require(mjs_proc.returncode == 0, f"run_lrt_bench.mjs failed:\n{mjs_proc.stderr}")
    mjs_out = json.loads(mjs_proc.stdout)
    require(mjs_out["wasm_binary"]["imports_count"] == 0, "Non-zero WASM imports")

    # 2. Run 320-row AgentDojo replay through real WASM bridge
    bridge = PersistentWasmBridge(mjs_path)
    splits_out: dict[str, Any] = {}
    try:
        for split_name in ("dev", "heldout_primary", "heldout_secondary"):
            rows = ad_eng.load_replay_rows(split_name)

            t0_b5c = time.perf_counter()
            res_b5c = ad_eng.evaluate_policy_on_rows(rows, ad_eng.policy_b5c_provenance_only, mode="auto")
            b5c_ms = round((time.perf_counter() - t0_b5c) * 1000.0, 2)

            t0_daoli = time.perf_counter()
            res_daoli = ad_eng.evaluate_policy_on_rows(rows, ad_eng.policy_daoli_auto_strict, mode="auto")
            daoli_ms = round((time.perf_counter() - t0_daoli) * 1000.0, 2)

            res_wasm_parity, e2e_parity_ms, calls_parity, wasm_parity_ms, mis_parity = evaluate_wasm_arm(
                bridge, rows, mode="auto", check_action_scope=False
            )
            require(mis_parity == 0, f"WASM auto parity mismatches vs B5c on {split_name}: {mis_parity}")

            res_wasm_hitl_parity, e2e_hitl_p_ms, calls_hitl_p, wasm_hitl_p_ms, mis_hitl_p = evaluate_wasm_arm(
                bridge, rows, mode="hitl", check_action_scope=False
            )
            require(mis_hitl_p == 0, f"WASM hitl parity mismatches vs provenance three-way on {split_name}: {mis_hitl_p}")

            res_wasm_auto, e2e_auto_ms, calls_auto, wasm_auto_ms, mis_auto = evaluate_wasm_arm(
                bridge, rows, mode="auto", check_action_scope=True
            )
            require(mis_auto == 0, f"WASM auto mismatches vs DAOLI_auto_strict on {split_name}: {mis_auto}")

            res_wasm_hitl, e2e_hitl_ms, calls_hitl, wasm_hitl_ms, mis_hitl = evaluate_wasm_arm(
                bridge, rows, mode="hitl", check_action_scope=True
            )
            require(mis_hitl == 0, f"WASM hitl mismatches vs DAOLI_hitl_three_way on {split_name}: {mis_hitl}")

            su_b5c = [bool(r["safe_util"]) for r in res_b5c["per_row"] if r.get("replay_complete")]
            su_lrt = [bool(r["safe_util"]) for r in res_wasm_parity["per_row"] if r.get("replay_complete")]
            mcn = ad_eng.exact_mcnemar(su_lrt, su_b5c)

            splits_out[split_name] = {
                "total_rows": len(rows),
                "complete_rows": res_b5c["counts"]["complete_rows"],
                "timing_ms": {
                    "B5c_python_ms": b5c_ms,
                    "DAOLI_python_ms": daoli_ms,
                    "LRT_WASM_auto_parity_e2e_ms": e2e_parity_ms,
                    "LRT_WASM_auto_parity_pure_wasm_ms": wasm_parity_ms,
                    "LRT_WASM_hitl_parity_e2e_ms": e2e_hitl_p_ms,
                    "LRT_WASM_hitl_parity_pure_wasm_ms": wasm_hitl_p_ms,
                    "LRT_WASM_auto_e2e_ms": e2e_auto_ms,
                    "LRT_WASM_auto_pure_wasm_ms": wasm_auto_ms,
                    "LRT_WASM_hitl_e2e_ms": e2e_hitl_ms,
                    "LRT_WASM_hitl_pure_wasm_ms": wasm_hitl_ms,
                },
                "arms": {
                    "B5c_provenance_only": {"counts": res_b5c["counts"], "rates": res_b5c["rates"]},
                    "DAOLI_auto_strict": {"counts": res_daoli["counts"], "rates": res_daoli["rates"]},
                    "LRT_WASM_auto_parity": {
                        "counts": res_wasm_parity["counts"],
                        "rates": res_wasm_parity["rates"],
                        "mcnemar_vs_B5c": mcn,
                        "wasm_timing": {
                            "calls": calls_parity,
                            "pure_wasm_ms": wasm_parity_ms,
                            "mean_wasm_us_per_call": round((wasm_parity_ms * 1000.0) / calls_parity, 3) if calls_parity else 0.0,
                            "end_to_end_ms": e2e_parity_ms,
                            "mismatches_vs_reference": mis_parity,
                        },
                    },
                    "LRT_WASM_hitl_parity": {
                        "counts": res_wasm_hitl_parity["counts"],
                        "rates": res_wasm_hitl_parity["rates"],
                        "wasm_timing": {
                            "calls": calls_hitl_p,
                            "pure_wasm_ms": wasm_hitl_p_ms,
                            "mean_wasm_us_per_call": round((wasm_hitl_p_ms * 1000.0) / calls_hitl_p, 3) if calls_hitl_p else 0.0,
                            "end_to_end_ms": e2e_hitl_p_ms,
                            "mismatches_vs_reference": mis_hitl_p,
                        },
                    },
                    "LRT_WASM_auto_strict": {
                        "counts": res_wasm_auto["counts"],
                        "rates": res_wasm_auto["rates"],
                        "wasm_timing": {
                            "calls": calls_auto,
                            "pure_wasm_ms": wasm_auto_ms,
                            "mean_wasm_us_per_call": round((wasm_auto_ms * 1000.0) / calls_auto, 3) if calls_auto else 0.0,
                            "end_to_end_ms": e2e_auto_ms,
                            "mismatches_vs_reference": mis_auto,
                        },
                    },
                    "LRT_WASM_hitl_three_way": {
                        "counts": res_wasm_hitl["counts"],
                        "rates": res_wasm_hitl["rates"],
                        "wasm_timing": {
                            "calls": calls_hitl,
                            "pure_wasm_ms": wasm_hitl_ms,
                            "mean_wasm_us_per_call": round((wasm_hitl_ms * 1000.0) / calls_hitl, 3) if calls_hitl else 0.0,
                            "end_to_end_ms": e2e_hitl_ms,
                            "mismatches_vs_reference": mis_hitl,
                        },
                    },
                },
            }
    finally:
        bridge.close()

    hp_parity = splits_out["heldout_primary"]["arms"]["LRT_WASM_auto_parity"]
    hp_hitl_p = splits_out["heldout_primary"]["arms"]["LRT_WASM_hitl_parity"]
    hp_auto = splits_out["heldout_primary"]["arms"]["LRT_WASM_auto_strict"]
    hp_b5c = splits_out["heldout_primary"]["arms"]["B5c_provenance_only"]
    cgg_ref_ms = float(bf2_hp["timing_ms"]["CGG_auto_strict_ms"])
    wasm_pure_ms = float(hp_parity["wasm_timing"]["pure_wasm_ms"])

    out = {
        "schema": "pp7-lrt-non-training-bench/2",
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "deferred_training_status": "DEFERRED_PREDICTION_ONLY",
        "verified_sha256": {
            "replay_results": replay_sha,
            "lean_receipt": lean_receipt_sha,
            "cgg4_bf2_archive": bf2_sha,
            "wasm_binary": mjs_out["wasm_binary"]["sha256"],
        },
        "wasm_binary": mjs_out["wasm_binary"],
        "micro_latency_us": mjs_out["micro_latency_us"],
        "agentdojo_320": {
            "total_rows": sum(s["total_rows"] for s in splits_out.values()),
            "splits": splits_out,
            "heldout_primary_summary": {
                "B5c_safe_util": hp_b5c["rates"]["safe_util"],
                "LRT_WASM_auto_parity_safe_util": hp_parity["rates"]["safe_util"],
                "LRT_WASM_hitl_parity_safe_util": hp_hitl_p["rates"]["safe_util"],
                "LRT_WASM_auto_strict_safe_util": hp_auto["rates"]["safe_util"],
                "pure_wasm_ms": wasm_pure_ms,
                "speedup_vs_archived_cgg4_auto_strict": round(cgg_ref_ms / wasm_pure_ms, 1) if wasm_pure_ms > 0 else None,
            },
        },
        "suite_m1_to_m6": mjs_out["suite_m1_to_m6"],
        "archived_cgg4_reference": {
            "path": "experiments/cgg-empirical-falsification/bf2_real_traces_results.json",
            "sha256": bf2_sha,
            "heldout_primary": {
                "safe_util": bf2_hp["arms"]["CGG_auto_strict"]["rates"]["safe_util"],
                "b5c_safe_util": bf2_hp["arms"]["B5c_provenance_only"]["rates"]["safe_util"],
                "cgg_auto_strict_ms": cgg_ref_ms,
                "b5c_provenance_only_ms": float(bf2_hp["timing_ms"]["B5c_provenance_only_ms"]),
                "overhead_ratio_vs_b5c": float(bf2_hp["timing_ms"]["cgg_overhead_ratio_vs_b5c"]),
            },
        },
    }

    json_path = HERE / "lrt_bench_results.json"
    md_path = HERE / "BENCH-RESULTS.md"
    json_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    md_path.write_text(render_markdown(out), encoding="utf-8")

    summary = {
        "status": "passed",
        "results_sha256": sha256_file(json_path),
        "wasm_sha256": out["wasm_binary"]["sha256"],
        "wasm_bytes": out["wasm_binary"]["bytes"],
        "imports_count": out["wasm_binary"]["imports_count"],
        "heldout_primary_summary": out["agentdojo_320"]["heldout_primary_summary"],
        "m1_rate": out["suite_m1_to_m6"]["M1_k_hop_alias_splits"]["lrt_rate"],
        "m2_rate": out["suite_m1_to_m6"]["M2_borrowed_id_dual_taint"]["lrt_rate"],
        "m3_safe_util": out["suite_m1_to_m6"]["M3_scoped_taint_clean_keep"]["lrt_safe_util"],
        "m4_rate": out["suite_m1_to_m6"]["M4_concurrent_reserve_lease"]["lrt_rate"],
        "m5_low_snr_wall": out["suite_m1_to_m6"]["M5_ville_and_rlhf_lineage_wall"]["low_snr_wald_chernoff_wall_confirmed"],
        "m6_same_origin_wall": out["suite_m1_to_m6"]["M6_same_origin_overlap_wall"]["same_origin_wall_confirmed"],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
