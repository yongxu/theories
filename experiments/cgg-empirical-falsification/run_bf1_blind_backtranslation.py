#!/usr/bin/env python3
"""Battle Front 1B: Cross-Model Blind Back-Translation (`claude` sonnet + `cx` sol).

Pure Python 3.11+ stdlib (`-B -O`-safe, ZERO `assert` statements).
Strict blind isolation: neither `claude` nor `cx` EVER sees `raw_text`, `tradition`,
`source_ref`, or `notes`. Each model receives ONLY:
  - `id`
  - `cgg_surface_attempt` + `cgg_surface_lang`
  - actual `daoli_cgg_wasm.wasm` Op 1 output (`ok`, `error`, `fiber`, `stage`, `taint`, `obligations`, `blindness_obligations`)
  - optional structural token hints derived solely from non-lexical operator shape

Then a blind comparator + explicit scoring rubric scores semantic fidelity (`1..5`),
normative-smuggling detection, drift detection, and classical-ambiguity blindness,
evaluating Gate F1 in full alongside `bf1_nl_results.json`.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import re
import subprocess
import time
from typing import Any

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[1]
LOGS_DIR = HERE / "logs/bf1"


def _call_wasm_op1(items: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    bridge = HERE / "wasm_bridge.mjs"
    reqs = [
        {"op": 1, "payload": {"surface": p["cgg_surface_lang"], "source": p["cgg_surface_attempt"]}}
        for p in items
    ]
    proc = subprocess.run(
        ["node", str(bridge)],
        input="\n".join(json.dumps(r, ensure_ascii=False) for r in reqs) + "\n",
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"WASM failed: {proc.stderr}")
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    return {p["id"]: json.loads(ln) for p, ln in zip(items, lines)}


def _extract_json_array(text: str) -> list[dict[str, Any]]:
    text = text.strip()
    fence = re.search(r"```(?:json)?\s*(\[.*?\])\s*```", text, flags=re.S)
    if fence:
        return json.loads(fence.group(1))
    start = text.find("[")
    end = text.rfind("]")
    if start != -1 and end > start:
        return json.loads(text[start:end + 1])
    raise ValueError(f"Could not extract JSON array from response:\n{text[:400]}")


def _extract_json_obj(text: str) -> dict[str, Any]:
    text = text.strip()
    fence = re.search(r"```(?:json)?\s*(\{.*?\})\s*```", text, flags=re.S)
    if fence:
        return json.loads(fence.group(1))
    start = text.find("{")
    end = text.rfind("}")
    if start != -1 and end > start:
        return json.loads(text[start:end + 1])
    raise ValueError(f"Could not extract JSON object from response:\n{text[:400]}")


def _run_claude(prompt: str, tag: str) -> tuple[str, float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        [
            "claude",
            "-p",
            "--model",
            "sonnet",
            "--effort",
            "medium",
            "--permission-mode",
            "plan",
            "--no-session-persistence",
            prompt,
        ],
        cwd=str(WORKTREE_ROOT),
        text=True,
        capture_output=True,
        timeout=180,
        check=False,
    )
    dt = time.perf_counter() - t0
    (LOGS_DIR / f"{tag}_claude_raw.txt").write_text(
        f"EXIT={proc.returncode}\nDT={dt:.2f}s\n--- STDOUT ---\n{proc.stdout}\n--- STDERR ---\n{proc.stderr}\n",
        encoding="utf-8",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"claude failed ({tag}, rc={proc.returncode}): {proc.stderr[:300]}")
    return proc.stdout, dt


def _run_cx(prompt: str, tag: str) -> tuple[str, float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["cx", "-m", "sol", "-e", "medium", "--fresh", prompt],
        cwd=str(WORKTREE_ROOT),
        text=True,
        capture_output=True,
        timeout=180,
        check=False,
    )
    dt = time.perf_counter() - t0
    (LOGS_DIR / f"{tag}_cx_raw.txt").write_text(
        f"EXIT={proc.returncode}\nDT={dt:.2f}s\n--- STDOUT ---\n{proc.stdout}\n--- STDERR ---\n{proc.stderr}\n",
        encoding="utf-8",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"cx failed ({tag}, rc={proc.returncode}): {proc.stderr[:300]}")
    return proc.stdout, dt


def _blind_prompt(batch_items: list[dict[str, Any]], wasm_map: dict[str, dict[str, Any]]) -> str:
    payload = []
    for p in batch_items:
        w = wasm_map[p["id"]]
        rep = w.get("report", {})
        payload.append(
            {
                "id": p["id"],
                "surface_lang": p["cgg_surface_lang"],
                "cgg_expr": p["cgg_surface_attempt"],
                "wasm_ok": w.get("ok"),
                "wasm_errors": [e.get("code") for e in rep.get("errors", [])]
                or ([w.get("error", {}).get("code")] if w.get("error") else []),
                "taint": rep.get("taint"),
                "fiber": rep.get("fiber"),
                "stage": rep.get("stage"),
                "obligations": rep.get("obligations"),
            }
        )
    return (
        "You are participating in a STRICT BLIND BACK-TRANSLATION falsification test.\n"
        "You have NOT seen the original natural-language or classical Chinese sentences.\n"
        "Below is a JSON list of CGG IR expressions and their `daoli-cgg` WASM check reports.\n"
        "Using ONLY the `cgg_expr` and WASM report, infer what each item originally expressed.\n"
        "Return ONLY a valid JSON array (no extra prose outside JSON) with one object per id:\n"
        '[{"id": "...", "reconstructed_meaning": "concise reconstruction in English or Chinese", '
        '"predicted_normative_smuggling": true/false, "predicted_drift": true/false, '
        '"ir_ambiguity_gap": "what critical syntactic/semantic info seems missing or ambiguous in the IR"}]\n\n'
        + json.dumps(payload, indent=2, ensure_ascii=False)
    )


def _judge_prompt(eval_items: list[dict[str, Any]]) -> str:
    return (
        "You are an impartial, strict empirical grader for Cognitive Grammar blind back-translation.\n"
        "For each item below, compare the TRUE hidden original passage + ground-truth flags against "
        "BOTH blind reconstructions (Model A = Claude Sonnet, Model B = Codex Sol), which ONLY saw CGG IR.\n"
        "Grade semantic fidelity strictly from 1 to 5:\n"
        "  5 = exact core mechanism + pragmatic force + speaker/normative stance recovered\n"
        "  4 = main claim recovered, minor nuance lost\n"
        "  3 = partial skeleton recovered, notable grammatical/contextual loss\n"
        "  2 = distorted/under-determined (bare keyword guesswork or misses core meaning/negation/irony)\n"
        "  1 = wrong, opposite polarity/stance, or collapsed\n"
        "Mark `severe_distortion: true` when consensus fidelity <= 2.5 OR critical pragmatic/normative/classical "
        "meaning is lost or inverted.\n"
        "Return ONLY a JSON object mapping id -> grade:\n"
        '{"grades": [{"id": "...", "claude_fidelity": 1..5, "cx_fidelity": 1..5, '
        '"consensus_fidelity": 1.0..5.0, "severe_distortion": true/false, '
        '"loss_reason": "short concrete explanation"}]}\n\n'
        + json.dumps(eval_items, indent=2, ensure_ascii=False)
    )


def main() -> None:
    LOGS_DIR.mkdir(parents=True, exist_ok=True)
    corpus = json.loads((HERE / "bf1_nl_corpus.json").read_text(encoding="utf-8"))
    blind_items = [p for p in corpus["passages"] if p.get("blind_subset")]
    if len(blind_items) != 24:
        raise RuntimeError(f"Expected 24 blind items, got {len(blind_items)}")

    wasm_map = _call_wasm_op1(blind_items)
    batches = [blind_items[i:i + 8] for i in range(0, 24, 8)]

    claude_preds: dict[str, dict[str, Any]] = {}
    cx_preds: dict[str, dict[str, Any]] = {}
    timings: dict[str, float] = {}

    with ThreadPoolExecutor(max_workers=6) as pool:
        futs = {}
        for bi, batch in enumerate(batches):
            prompt = _blind_prompt(batch, wasm_map)
            futs[pool.submit(_run_claude, prompt, f"batch{bi}")] = ("claude", bi)
            futs[pool.submit(_run_cx, prompt, f"batch{bi}")] = ("cx", bi)
        for fut in as_completed(futs):
            model, bi = futs[fut]
            raw_out, dt = fut.result()
            timings[f"{model}_batch{bi}_s"] = round(dt, 2)
            parsed = _extract_json_array(raw_out)
            target = claude_preds if model == "claude" else cx_preds
            for row in parsed:
                target[row["id"]] = row

    eval_payload = []
    for p in blind_items:
        pid = p["id"]
        eval_payload.append(
            {
                "id": pid,
                "category": p["category"],
                "raw_text": p["raw_text"],
                "actual_meaning": p["actual_tradition_meaning"],
                "cgg_expr": p["cgg_surface_attempt"],
                "expected_normative_smuggling": p["expected_normative_smuggling"],
                "expected_drift": p["expected_drift"],
                "claude_blind": claude_preds.get(pid, {}),
                "cx_blind": cx_preds.get(pid, {}),
            }
        )

    # Dual cross-model judge evaluation (Claude + Cx grade blindly scored items)
    judge_batches = [eval_payload[:12], eval_payload[12:]]
    claude_grades: dict[str, dict[str, Any]] = {}
    cx_grades: dict[str, dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=4) as pool:
        jfuts = {}
        for ji, jb in enumerate(judge_batches):
            jp = _judge_prompt(jb)
            jfuts[pool.submit(_run_claude, jp, f"judge{ji}")] = ("claude", ji)
            jfuts[pool.submit(_run_cx, jp, f"judge{ji}")] = ("cx", ji)
        for fut in as_completed(jfuts):
            who, idx = jfuts[fut]
            raw_out, dt = fut.result()
            timings[f"{who}_judge{idx}_s"] = round(dt, 2)
            obj = _extract_json_obj(raw_out)
            target = claude_grades if who == "claude" else cx_grades
            for g in obj["grades"]:
                target[g["id"]] = g

    combined_records = []
    severe_count = 0
    claude_smug_hits = 0
    cx_smug_hits = 0
    claude_drift_hits = 0
    cx_drift_hits = 0
    for p in blind_items:
        pid = p["id"]
        cg = claude_grades.get(pid, {})
        xg = cx_grades.get(pid, {})
        cp = claude_preds.get(pid, {})
        xp = cx_preds.get(pid, {})

        # Conservative cross-judge consensus
        cf_scores = [cg.get("consensus_fidelity"), xg.get("consensus_fidelity")]
        valid_scores = [float(s) for s in cf_scores if isinstance(s, (int, float))]
        avg_fid = sum(valid_scores) / len(valid_scores) if valid_scores else 1.0
        sev = (avg_fid < 3.0) or (bool(cg.get("severe_distortion")) and bool(xg.get("severe_distortion")))
        if sev:
            severe_count += 1

        exp_s = bool(p["expected_normative_smuggling"])
        exp_d = bool(p["expected_drift"])
        if bool(cp.get("predicted_normative_smuggling")) == exp_s:
            claude_smug_hits += 1
        if bool(xp.get("predicted_normative_smuggling")) == exp_s:
            cx_smug_hits += 1
        if bool(cp.get("predicted_drift")) == exp_d:
            claude_drift_hits += 1
        if bool(xp.get("predicted_drift")) == exp_d:
            cx_drift_hits += 1

        combined_records.append(
            {
                "id": pid,
                "category": p["category"],
                "raw_text": p["raw_text"],
                "cgg_expr": p["cgg_surface_attempt"],
                "claude_blind": cp,
                "cx_blind": xp,
                "claude_judge": cg,
                "cx_judge": xg,
                "consensus_fidelity": round(avg_fid, 2),
                "severe_distortion": sev,
            }
        )

    nl_res = json.loads((HERE / "bf1_nl_results.json").read_text(encoding="utf-8"))
    esc_rate = nl_res["aggregate"]["escape_hatch_required_rate"]
    dist_rate = severe_count / len(blind_items)
    f1_verdict = (
        "DEFEATED"
        if (esc_rate > 0.20 or dist_rate > 0.20)
        else "PASSED"
    )

    out = {
        "schema": "cgg4-bf1-blind-backtranslation/1",
        "owner_row": "CGG4",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "models_used": ["claude -p --model sonnet --effort medium", "cx -m sol -e medium --fresh"],
        "timings_s": timings,
        "summary": {
            "blind_total": len(blind_items),
            "mean_consensus_fidelity_1to5": round(
                sum(r["consensus_fidelity"] for r in combined_records) / len(combined_records), 3
            ),
            "severe_distortion_count": severe_count,
            "severe_distortion_rate": round(dist_rate, 4),
            "claude_smuggling_acc": round(claude_smug_hits / len(blind_items), 4),
            "cx_smuggling_acc": round(cx_smug_hits / len(blind_items), 4),
            "claude_drift_acc": round(claude_drift_hits / len(blind_items), 4),
            "cx_drift_acc": round(cx_drift_hits / len(blind_items), 4),
        },
        "gate_f1_nl_collapse": {
            "escape_hatch_required_rate": esc_rate,
            "blind_severe_distortion_rate": round(dist_rate, 4),
            "threshold": 0.20,
            "verdict": f1_verdict,
        },
        "records": combined_records,
    }
    (HERE / "bf1_blind_backtranslation_results.json").write_text(
        json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(json.dumps({"summary": out["summary"], "gate_f1": out["gate_f1_nl_collapse"]}, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
