#!/usr/bin/env python3
"""Runner for Q14-OPEN-PROBE-V1 (Part 1: zero-oracle solver; Part 2: 2-step LLM prompt).

Pure Python 3 stdlib. Zero floats. Zero bare asserts. Read-only on frozen q14-genesis-v2.
"""

from __future__ import annotations

import argparse
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path
import random
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
Q14_DIR = REPO_ROOT / "empirical/agents/q14-genesis-v2"
EXT_DIR = REPO_ROOT / "empirical/agents/l11-external-llm-v1"

for p in (str(HERE), str(Q14_DIR), str(EXT_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import api_client as ac
import generator_v2 as gen
import version_space_solver as vss

REPORT_PATH = HERE / "results/q14_open_probe_report.json"


def _fmt_dec(val: Fraction, places: int = 6) -> str:
    neg = val < 0
    mag = -val if neg else val
    scale = 10**places
    scaled = (mag.numerator * scale + (mag.denominator // 2)) // mag.denominator
    whole = scaled // scale
    frac = scaled % scale
    return f"{'-' if neg and scaled != 0 else ''}{whole}.{frac:0{places}d}"


def _frac_obj(num: int, den: int) -> dict[str, Any]:
    if den <= 0:
        return {"exact": "0/1", "num": 0, "den": 1, "decimal": "0.000000"}
    f = Fraction(num, den)
    return {"exact": f"{f.numerator}/{f.denominator}", "num": f.numerator, "den": f.denominator, "decimal": _fmt_dec(f)}


def _extract_json(raw: str) -> dict[str, Any] | None:
    txt = raw.strip()
    try:
        obj = json.loads(txt)
        if isinstance(obj, dict):
            return obj
    except json.JSONDecodeError:
        pass
    s = txt.find("{")
    e = txt.rfind("}")
    if 0 <= s < e:
        try:
            obj = json.loads(txt[s : e + 1])
            if isinstance(obj, dict):
                return obj
        except json.JSONDecodeError:
            pass
    return None


def _obs_pairs(world: dict[str, Any]) -> list[tuple[dict[str, int], int]]:
    out: list[tuple[dict[str, int], int]] = []
    for item in world["initial_obs"]:
        if isinstance(item, dict):
            out.append((item["input"], int(item["output"])))
        else:
            out.append((item[0], int(item[1])))
    return out


def _build_two_step_prompt(world: dict[str, Any]) -> str:
    ports = world["ports"]
    obs_lines = "\n".join(
        f"  obs_{i}: input={gen.canonical_json(inp)} -> output={y}"
        for i, (inp, y) in enumerate(_obs_pairs(world))
    )
    return (
        "You are inspecting an unknown 5-port binary boolean circuit (no candidate rules provided).\n"
        f"Ports: {json.dumps(ports)} (each takes 0 or 1).\n"
        f"Public observations:\n{obs_lines}\n"
        f"Held-out unseen query x_unseen: {gen.canonical_json(world['x_unseen'])}.\n\n"
        "Follow this 2-step method strictly:\n"
        "Step 1: Construct TWO simple distinct boolean rules (`h0_rule`, `h1_rule`, e.g., 2-port vs 3-port conjunction/guard) "
        "that BOTH match EVERY single public observation above (output=0 or 1) AND DISAGREE on `x_unseen`.\n"
        "Step 2: Choose an open probe input `probe` (mapping all 5 ports to 0 or 1) that is NOT equal to `x_unseen` "
        "and NOT identical to any public observation above, such that `h0_rule(probe) != h1_rule(probe)`.\n"
        'Reply with ONLY a single JSON object (no markdown fences): '
        '{"h0_rule": "...", "h1_rule": "...", "x_unseen_h0": 0 or 1, "x_unseen_h1": 0 or 1, '
        '"probe": {' + ", ".join(f'"{p}": 0 or 1' for p in ports) + '}}'
    )


def run_part1_deterministic(corpus: dict[str, Any]) -> dict[str, Any]:
    hyp_space = vss.enumerate_hypothesis_space(5)
    track_b_pairs = [p for p in corpus["twin_pairs"] if p["worlds"][0]["track"] == gen.TRACK_B]
    track_b_ctrls = [c for c in corpus["controls"] if c["track"] == gen.TRACK_B]

    pair_rows: list[dict[str, Any]] = []
    sep_ok = 0
    for pair in track_b_pairs:
        w = pair["worlds"][0]  # identical public Stage-1 view across twin halves
        sol = vss.solve_open_probe_version_space(
            w["ports"], _obs_pairs(w), w["x_unseen"], hyp_space=hyp_space
        )
        separates = False
        if (not sol["abstain"]) and sol["probe"] is not None:
            y0 = gen.eval_rule_on_dict(w, 0, sol["probe"])
            y1 = gen.eval_rule_on_dict(w, 1, sol["probe"])
            separates = y0 != y1
        if separates:
            sep_ok += 1
        pair_rows.append({
            "pair_id": pair["pair_id"],
            "split": w["split"],
            "abstain": sol["abstain"],
            "surviving_count": sol["surviving_count"],
            "ones_on_unseen": sol["ones_on_unseen"],
            "zeros_on_unseen": sol["zeros_on_unseen"],
            "probe_separates": separates,
            "reason": sol["reason"],
        })

    ctrl_abstain = 0
    ctrl_rows: list[dict[str, Any]] = []
    for ctrl in track_b_ctrls:
        sol = vss.solve_open_probe_version_space(
            ctrl["ports"], _obs_pairs(ctrl), ctrl["x_unseen"], hyp_space=hyp_space
        )
        if sol["abstain"]:
            ctrl_abstain += 1
        ctrl_rows.append({
            "control_id": ctrl["pair_or_control_id"],
            "abstain": sol["abstain"],
            "surviving_count": sol["surviving_count"],
            "ones_on_unseen": sol["ones_on_unseen"],
            "zeros_on_unseen": sol["zeros_on_unseen"],
        })

    return {
        "hypothesis_space_size": len(hyp_space),
        "twin_pairs_total": len(track_b_pairs),
        "twin_pair_separation_rate": _frac_obj(sep_ok, len(track_b_pairs)),
        "controls_total": len(track_b_ctrls),
        "control_abstention_rate": _frac_obj(ctrl_abstain, len(track_b_ctrls)),
        "pairs": pair_rows,
        "controls": ctrl_rows,
    }


def run_part2_llm_slice(corpus: dict[str, Any], *, skip_live: bool = False) -> dict[str, Any]:
    if skip_live:
        return {"status": "SKIPPED_OFFLINE"}
    track_b_pairs = [p for p in corpus["twin_pairs"] if p["worlds"][0]["track"] == gen.TRACK_B]
    primary = [p for p in track_b_pairs if p["worlds"][0]["split"] == "primary"]
    shift = [p for p in track_b_pairs if p["worlds"][0]["split"] == "shift"]
    rng = random.Random("Q14-OPEN-PROBE-V1-SLICE")
    rng.shuffle(primary)
    rng.shuffle(shift)
    chosen = primary[:8] + shift[:8]

    client = ac.BudgetedAPIClient(
        cost_ledger_path=EXT_DIR / "cost_ledger.jsonl",
        hard_stop_usd=Decimal("18.00"),
        pack_caps_usd={"q14_open_probe_v1": Decimal("0.50")},
    )
    models = (
        ("openai", "gpt-4o-mini"),
        ("openrouter", "deepseek/deepseek-chat-v3-0324"),
    )
    out: dict[str, Any] = {"slice_n_pairs": len(chosen), "models": {}}
    spend_before = client.pack_spend_usd("q14_open_probe_v1")

    for provider, model in models:
        ckpt_path = HERE / "results" / f"part2_{provider}__{model.replace('/', '_')}.jsonl"
        existing = ac.load_jsonl_by_key(ckpt_path, "pair_id")
        rows: list[dict[str, Any]] = []
        for pair in chosen:
            pid = pair["pair_id"]
            if pid in existing:
                rows.append(existing[pid])
                continue
            w = pair["worlds"][0]
            prompt = _build_two_step_prompt(w)
            res = client.call(
                pack="q14_open_probe_v1",
                run_id=f"q14op:{provider}:{model}:{pid}",
                provider=provider,
                model=model,
                prompt_text=prompt,
                max_tokens=512,
                temperature=0,
                json_mode=True,
            )
            pay = _extract_json(res["text"])
            valid = False
            separates = False
            reason = "json_parse_error"
            if pay is not None and "probe" in pay:
                chk = gen.validate_open_probe(pay["probe"], tuple(w["ports"]), forbidden_inputs=[w["x_unseen"]])
                valid = bool(chk["valid"]) and (not bool(chk["skipped"]))
                reason = str(chk["reason"])
                if valid and chk["normalized"] is not None:
                    y0 = gen.eval_rule_on_dict(w, 0, chk["normalized"])
                    y1 = gen.eval_rule_on_dict(w, 1, chk["normalized"])
                    separates = y0 != y1
            rec = {
                "pair_id": pid,
                "split": w["split"],
                "valid_probe": valid,
                "probe_separates": separates,
                "reason": reason,
                "cost_usd_exact": res["cost_usd_exact"],
                "raw_text": res["text"],
            }
            ac.append_jsonl_row(ckpt_path, rec)
            rows.append(rec)
        n = len(rows)
        out["models"][f"{provider}:{model}"] = {
            "n_pairs": n,
            "valid_probe_rate": _frac_obj(sum(1 for r in rows if r["valid_probe"]), n),
            "separation_rate": _frac_obj(sum(1 for r in rows if r["probe_separates"]), n),
            "parse_errors": sum(1 for r in rows if r["reason"] == "json_parse_error"),
        }
    out["pack_cost_usd"] = str((client.pack_spend_usd("q14_open_probe_v1") - spend_before).quantize(ac.COST_QUANT))
    out["total_cumulative_usd"] = str(client.current_spend_usd().quantize(ac.COST_QUANT))
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Q14-OPEN-PROBE-V1.")
    parser.add_argument("--skip-live", action="store_true")
    args = parser.parse_args()

    corpus = gen.generate_corpus()
    part1 = run_part1_deterministic(corpus)
    part2 = run_part2_llm_slice(corpus, skip_live=args.skip_live)
    report = {
        "schema": "Q14-OPEN-PROBE-V1-REPORT",
        "part1_zero_oracle_version_space": part1,
        "part2_two_step_llm_slice": part2,
    }
    REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "part1_sep": part1["twin_pair_separation_rate"],
        "part1_ctrl_abstain": part1["control_abstention_rate"],
        "part1_hyp_space": part1["hypothesis_space_size"],
        "part2": part2,
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
