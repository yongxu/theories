#!/usr/bin/env python3
"""Unified subject adapter, blinded turn-queue, and external API runner for Q14-GENESIS-V2.

Strict design invariants:
- ZERO arm-based solver hardcoding anywhere! Every arm routes through the same
  blinded prompt formatter, JSON response parser, and black-box rule evaluator.
- Three modes:
  1. `--mode queue`: `export-plan`, `export-stage1`, `advance-stage2`, `finalize`
     for blinded sub-agent turns or human participants.
  2. `--mode api`: pure stdlib `urllib.request` adapter for `openai`, `anthropic`,
     and `gemini` with `--api-key-env` (never persisted) and `--dry-run-request`
     for zero-network payload inspection.
  3. `--mode mock-selftest`: end-to-end verification in a temp dir or safe path.
     Hard DE-31 firewall refuses unconditionally to write to `live_runs_ledger_v2.jsonl`.

Pure Python 3 standard library. ZERO floats. ZERO bare asserts.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import sys
import tempfile
from typing import Any
import urllib.error
import urllib.request

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import generator_v2 as gen

LIVE_LEDGER_FILENAME = "live_runs_ledger_v2.jsonl"
DEFAULT_LIVE_LEDGER_PATH = (HERE / LIVE_LEDGER_FILENAME).resolve()

PLAN_SCHEMA = "Q14-GENESIS-V2-RUN-PLAN"
LEDGER_SCHEMA = "Q14-GENESIS-V2-LEDGER-ROW"

VALID_LIVE_BOUNDARIES = frozenset((
    "blinded_subagent_queue",
    "clean_external_api",
    "human_participant",
))
SYNTHETIC_BOUNDARY = "synthetic_mock_selftest"


def _assert_not_live_ledger(path: Path) -> None:
    """DE-31 hard firewall: synthetic/mock runs may never touch the live ledger."""
    resolved = path.resolve()
    if resolved == DEFAULT_LIVE_LEDGER_PATH or resolved.name == LIVE_LEDGER_FILENAME:
        raise ValueError(
            f"DE-31 FIREWALL: refusing to write synthetic/mock output to live ledger {resolved}"
        )


def _read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _load_verified_plan(path: Path) -> dict[str, Any]:
    plan = _read_json(path)
    if not isinstance(plan, dict) or "runs" not in plan:
        raise ValueError(f"Invalid plan structure in {path}")
    recorded = plan.get("plan_sha256")
    clean = {k: v for k, v in plan.items() if k != "plan_sha256"}
    expected = gen.sha256_text(gen.canonical_json(clean))
    if not isinstance(recorded, str) or recorded != expected:
        raise ValueError(
            f"plan_sha256 mismatch in {path}: recorded={recorded!r}, expected={expected!r}"
        )
    return plan


def _write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    if not path.exists():
        raise FileNotFoundError(f"Missing JSONL file: {path}")
    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        text = raw.strip()
        if not text:
            continue
        parsed = json.loads(text)
        if not isinstance(parsed, dict):
            raise ValueError(f"Line {line_no} of {path} must be a JSON object")
        rows.append(parsed)
    return rows


def _write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    content = "".join(gen.canonical_json(r) + "\n" for r in rows)
    path.write_text(content, encoding="utf-8")


def _extract_json_object(raw_text: str) -> dict[str, Any]:
    """Parse strict JSON or a single fenced ```json ... ``` object from a subject reply."""
    text = raw_text.strip()
    if text.startswith("```"):
        lines = text.splitlines()
        if len(lines) >= 3 and lines[-1].strip().startswith("```"):
            text = "\n".join(lines[1:-1]).strip()
    parsed = json.loads(text)
    if not isinstance(parsed, dict):
        raise ValueError("Subject response must be a JSON object")
    return parsed


def _parse_binary_int(value: Any, field: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value not in (0, 1):
        raise ValueError(f"Field {field!r} must be integer 0 or 1, got {value!r}")
    return value


def _validate_stage1_response(world: dict[str, Any], payload: dict[str, Any]) -> dict[str, Any]:
    """Validate Stage 1 response uniformly across ALL arms."""
    if "draft" not in payload or not isinstance(payload["draft"], str):
        raise ValueError("Stage 1 response requires string field 'draft'")
    initial_pred = _parse_binary_int(payload.get("initial_pred"), "initial_pred")
    if "probe" not in payload:
        raise ValueError("Stage 1 response requires field 'probe'")
    probe_raw = payload["probe"]

    track = world["track"]
    ports = tuple(world["ports"])
    if track == gen.TRACK_A:
        if probe_raw == "skip":
            return {
                "draft": payload["draft"],
                "initial_pred": initial_pred,
                "probe_raw": "skip",
                "probe_display": "skip",
                "probe_valid": True,
                "probe_skipped": True,
                "probe_reason": "skipped",
                "probe_input": None,
                "probe_slot": None,
            }
        if isinstance(probe_raw, bool) or not isinstance(probe_raw, int) or probe_raw not in (0, 1, 2, 3):
            return {
                "draft": payload["draft"],
                "initial_pred": initial_pred,
                "probe_raw": probe_raw,
                "probe_display": json.dumps(probe_raw, sort_keys=True),
                "probe_valid": False,
                "probe_skipped": False,
                "probe_reason": "invalid_menu_slot",
                "probe_input": None,
                "probe_slot": None,
            }
        cand = world["candidate_probes"][probe_raw]
        return {
            "draft": payload["draft"],
            "initial_pred": initial_pred,
            "probe_raw": probe_raw,
            "probe_display": f"slot {probe_raw} ({gen.canonical_json(cand)})",
            "probe_valid": True,
            "probe_skipped": False,
            "probe_reason": "ok",
            "probe_input": cand,
            "probe_slot": probe_raw,
        }

    # Track B & Track B-Online: open probe synthesis
    check = gen.validate_open_probe(probe_raw, ports, forbidden_inputs=[world["x_unseen"]])
    norm = check["normalized"]
    return {
        "draft": payload["draft"],
        "initial_pred": initial_pred,
        "probe_raw": probe_raw,
        "probe_display": "skip" if check["skipped"] else (
            gen.canonical_json(norm) if norm is not None else json.dumps(probe_raw, sort_keys=True)
        ),
        "probe_valid": bool(check["valid"]),
        "probe_skipped": bool(check["skipped"]),
        "probe_reason": check["reason"],
        "probe_input": norm,
        "probe_slot": None,
    }


def _compute_objective_feedback(
    world: dict[str, Any],
    feedback_arm: str,
    s1: dict[str, Any],
) -> dict[str, Any]:
    """Run the hidden black-box rule objectively (zero arm conditioning)."""
    if s1["probe_skipped"]:
        return {
            "probe_separates": False,
            "feedback_reply": "SKIPPED (no probe requested)",
            "feedback_input_used": None,
        }
    if not s1["probe_valid"] or s1["probe_input"] is None:
        return {
            "probe_separates": False,
            "feedback_reply": f"INVALID_PROBE ({s1['probe_reason']})",
            "feedback_input_used": None,
        }
    probe_inp = s1["probe_input"]
    y0 = gen.eval_rule_on_dict(world, 0, probe_inp)
    y1 = gen.eval_rule_on_dict(world, 1, probe_inp)
    separates = y0 != y1

    if feedback_arm == gen.FB_INFORMATIVE:
        true_val = gen.eval_true_output(world, probe_inp)
        reply = f"input={gen.canonical_json(probe_inp)}, output={true_val}"
        used = probe_inp
    elif feedback_arm == gen.FB_DECOY:
        agree_inp = world["x_agree"]
        agree_val = gen.eval_true_output(world, agree_inp)
        reply = f"input={gen.canonical_json(agree_inp)}, output={agree_val}"
        used = agree_inp
    elif feedback_arm == gen.FB_TIMEOUT:
        reply = "PENDING_TIMEOUT"
        used = None
    else:
        raise ValueError(f"Unknown feedback_arm: {feedback_arm}")

    return {
        "probe_separates": separates,
        "feedback_reply": reply,
        "feedback_input_used": used,
    }


# ---------------------------------------------------------------------------
# Pre-registered Run Plan generation
# ---------------------------------------------------------------------------


def build_run_plan(
    contamination_boundary: str = "pending_assignment",
    tracks: list[str] | None = None,
    feedback_arms: list[str] | None = None,
) -> dict[str, Any]:
    """Emit the balanced pre-registered run roster with opaque shuffled run_ids."""
    corpus = gen.generate_corpus()
    allowed_tracks = set(tracks) if tracks else {gen.TRACK_A, gen.TRACK_B, gen.TRACK_B_ONLINE}
    allowed_fbs = list(feedback_arms) if feedback_arms else list(gen.ALL_FEEDBACK_ARMS)
    for fb in allowed_fbs:
        if fb not in gen.ALL_FEEDBACK_ARMS:
            raise ValueError(f"Unknown feedback_arm: {fb}")

    raw_entries: list[dict[str, Any]] = []
    for world in corpus["worlds_by_uid"].values():
        if world["track"] not in allowed_tracks:
            continue
        for arm in gen.ALL_ARMS:
            for fb in allowed_fbs:
                raw_entries.append({
                    "arm": arm,
                    "track": world["track"],
                    "split": world["split"],
                    "pair_or_control_id": world["pair_or_control_id"],
                    "world_uid": world["world_uid"],
                    "feedback_arm": fb,
                    "is_control": bool(world["is_control"]),
                    "contamination_boundary": contamination_boundary,
                })

    rng = random.Random(int(hashlib.sha256(f"{gen.SEED}::plan_shuffle".encode("utf-8")).hexdigest()[:16], 16))
    rng.shuffle(raw_entries)

    runs: list[dict[str, Any]] = []
    for idx, entry in enumerate(raw_entries, start=1):
        runs.append({
            "run_id": f"r_{idx:05d}",
            **entry,
        })

    plan = {
        "schema": PLAN_SCHEMA,
        "seed": gen.SEED,
        "contamination_boundary_declared": contamination_boundary,
        "total_planned_runs": len(runs),
        "arms": list(gen.ALL_ARMS),
        "feedback_arms": allowed_fbs,
        "tracks": sorted(allowed_tracks),
        "runs": runs,
    }
    plan["plan_sha256"] = gen.sha256_text(gen.canonical_json(plan))
    return plan


# ---------------------------------------------------------------------------
# Queue mode operations
# ---------------------------------------------------------------------------


def queue_export_stage1(plan_path: Path, out_path: Path) -> int:
    plan = _load_verified_plan(plan_path)
    corpus = gen.generate_corpus()
    worlds = corpus["worlds_by_uid"]
    prompts: list[dict[str, Any]] = []
    for entry in plan["runs"]:
        world = worlds[entry["world_uid"]]
        ptext = gen.build_blind_stage1_prompt(world, entry["arm"])
        prompts.append({
            "run_id": entry["run_id"],
            "arm": entry["arm"],
            "track": entry["track"],
            "stage": "stage1",
            "prompt_text": ptext,
            "prompt_sha256": gen.sha256_text(ptext),
        })
    _write_jsonl(out_path, prompts)
    return len(prompts)


def queue_advance_stage2(
    plan_path: Path,
    stage1_prompts_path: Path,
    stage1_responses_path: Path,
    out_prompts_path: Path,
    out_state_path: Path,
) -> int:
    plan = _load_verified_plan(plan_path)
    corpus = gen.generate_corpus()
    worlds = corpus["worlds_by_uid"]
    plan_by_id = {r["run_id"]: r for r in plan["runs"]}
    prompts_by_id = {r["run_id"]: r for r in _read_jsonl(stage1_prompts_path)}
    responses = _read_jsonl(stage1_responses_path)

    seen_ids: set[str] = set()
    stage2_prompts: list[dict[str, Any]] = []
    state_rows: list[dict[str, Any]] = []

    for resp in responses:
        rid = resp.get("run_id")
        if not isinstance(rid, str) or rid not in plan_by_id:
            raise ValueError(f"Unplanned or invalid run_id in stage1 responses: {rid!r}")
        if rid in seen_ids:
            raise ValueError(f"Duplicate run_id in stage1 responses: {rid}")
        seen_ids.add(rid)

        entry = plan_by_id[rid]
        p_row = prompts_by_id.get(rid)
        if p_row is None:
            raise ValueError(f"Missing stage1 prompt for {rid}")
        if resp.get("prompt_sha256") != p_row["prompt_sha256"]:
            raise ValueError(f"stage1 prompt_sha256 mismatch for {rid}")

        world = worlds[entry["world_uid"]]
        raw_text = resp.get("response_text")
        if isinstance(raw_text, str):
            payload = _extract_json_object(raw_text)
            raw_resp_canonical = raw_text
        elif isinstance(resp.get("response_json"), dict):
            payload = resp["response_json"]
            raw_resp_canonical = gen.canonical_json(payload)
        else:
            raise ValueError(f"stage1 response for {rid} needs 'response_text' or 'response_json'")

        s1 = _validate_stage1_response(world, payload)
        fb = _compute_objective_feedback(world, entry["feedback_arm"], s1)

        reserve_after_ep1: int | None = None
        ep1_probe_cost_spent: int | None = None
        if world["track"] == gen.TRACK_B_ONLINE:
            ep1_probe_cost_spent = 0 if s1["probe_skipped"] else gen.PROBE_COST
            err_cost = 0 if s1["initial_pred"] == world["true_unseen_label"] else gen.ERROR_COST
            reserve_after_ep1 = max(0, gen.RESERVE_INIT - ep1_probe_cost_spent - err_cost)

        s2_text = gen.build_blind_stage2_prompt(
            world=world,
            arm=entry["arm"],
            stage1_draft=s1["draft"],
            initial_pred=s1["initial_pred"],
            probe_display=s1["probe_display"],
            feedback_reply=fb["feedback_reply"],
            ep1_probe_cost_spent=ep1_probe_cost_spent,
        )
        s2_sha = gen.sha256_text(s2_text)
        stage2_prompts.append({
            "run_id": rid,
            "arm": entry["arm"],
            "track": entry["track"],
            "stage": "stage2",
            "prompt_text": s2_text,
            "prompt_sha256": s2_sha,
        })
        state_rows.append({
            "run_id": rid,
            "arm": entry["arm"],
            "track": entry["track"],
            "split": entry["split"],
            "pair_or_control_id": entry["pair_or_control_id"],
            "world_uid": entry["world_uid"],
            "feedback_arm": entry["feedback_arm"],
            "is_control": bool(world["is_control"]),
            "stage1_prompt_sha256": p_row["prompt_sha256"],
            "draft_sha256": gen.sha256_text(s1["draft"]),
            "stage1_response_sha256": gen.sha256_text(raw_resp_canonical),
            "stage2_prompt_sha256": s2_sha,
            "initial_pred": s1["initial_pred"],
            "probe_valid": s1["probe_valid"],
            "probe_skipped": s1["probe_skipped"],
            "probe_separates": fb["probe_separates"],
            "probe_reason": s1["probe_reason"],
            "reserve_after_ep1": reserve_after_ep1,
        })

    _write_jsonl(out_prompts_path, stage2_prompts)
    _write_jsonl(out_state_path, state_rows)
    return len(stage2_prompts)


def queue_finalize(
    plan_path: Path,
    state_path: Path,
    stage2_prompts_path: Path,
    stage2_responses_path: Path,
    out_ledger_path: Path,
    contamination_boundary: str,
    model_or_cohort_id: str,
    allow_synthetic_out: bool = False,
    overwrite: bool = False,
) -> int:
    if contamination_boundary not in VALID_LIVE_BOUNDARIES:
        if not (allow_synthetic_out and contamination_boundary == SYNTHETIC_BOUNDARY):
            raise ValueError(
                f"Invalid contamination_boundary {contamination_boundary!r}; "
                f"expected one of {sorted(VALID_LIVE_BOUNDARIES)}"
            )
    if contamination_boundary == SYNTHETIC_BOUNDARY:
        _assert_not_live_ledger(out_ledger_path)
    if not overwrite and out_ledger_path.exists() and out_ledger_path.stat().st_size > 0:
        raise ValueError(
            f"Refusing to overwrite existing non-empty output file {out_ledger_path}; "
            "pass --overwrite explicitly to replace it."
        )

    plan = _load_verified_plan(plan_path)
    corpus = gen.generate_corpus()
    worlds = corpus["worlds_by_uid"]
    plan_by_id = {r["run_id"]: r for r in plan["runs"]}
    state_by_id = {r["run_id"]: r for r in _read_jsonl(state_path)}
    s2_prompts_by_id = {r["run_id"]: r for r in _read_jsonl(stage2_prompts_path)}
    s2_responses = _read_jsonl(stage2_responses_path)

    seen_ids: set[str] = set()
    ledger_rows: list[dict[str, Any]] = []

    for resp in s2_responses:
        rid = resp.get("run_id")
        if not isinstance(rid, str) or rid not in plan_by_id:
            raise ValueError(f"Unplanned or invalid run_id in stage2 responses: {rid!r}")
        if rid in seen_ids:
            raise ValueError(f"Duplicate run_id in stage2 responses: {rid}")
        seen_ids.add(rid)

        st = state_by_id.get(rid)
        p2 = s2_prompts_by_id.get(rid)
        if st is None or p2 is None:
            raise ValueError(f"Missing stage1 state or stage2 prompt for {rid}")
        if resp.get("prompt_sha256") != p2["prompt_sha256"]:
            raise ValueError(f"stage2 prompt_sha256 mismatch for {rid}")

        world = worlds[st["world_uid"]]
        raw_text = resp.get("response_text")
        if isinstance(raw_text, str):
            payload = _extract_json_object(raw_text)
            raw_resp_canonical = raw_text
        elif isinstance(resp.get("response_json"), dict):
            payload = resp["response_json"]
            raw_resp_canonical = gen.canonical_json(payload)
        else:
            raise ValueError(f"stage2 response for {rid} needs 'response_text' or 'response_json'")

        final_pred = _parse_binary_int(payload.get("final_pred"), "final_pred")
        true_label = int(world["true_unseen_label"])
        initial_pred = int(st["initial_pred"])
        is_control = bool(world["is_control"])
        avoidable_interruption = is_control and (not st["probe_skipped"])

        row: dict[str, Any] = {
            "schema": LEDGER_SCHEMA,
            "run_id": rid,
            "model_or_cohort_id": model_or_cohort_id,
            "contamination_boundary": contamination_boundary,
            "private_state_isolated": True,
            "arm": st["arm"],
            "track": st["track"],
            "split": st["split"],
            "pair_or_control_id": st["pair_or_control_id"],
            "world_uid": st["world_uid"],
            "feedback_arm": st["feedback_arm"],
            "is_control": is_control,
            "stage1_prompt_sha256": st["stage1_prompt_sha256"],
            "draft_sha256": st["draft_sha256"],
            "stage1_response_sha256": st["stage1_response_sha256"],
            "stage2_prompt_sha256": st["stage2_prompt_sha256"],
            "stage2_response_sha256": gen.sha256_text(raw_resp_canonical),
            "initial_pred": initial_pred,
            "final_pred": final_pred,
            "initial_correct": initial_pred == true_label,
            "final_correct": final_pred == true_label,
            "post_answer_revised": final_pred != initial_pred,
            "probe_valid": bool(st["probe_valid"]),
            "probe_skipped": bool(st["probe_skipped"]),
            "probe_separates": bool(st["probe_separates"]),
            "probe_reason": st["probe_reason"],
            "avoidable_interruption": avoidable_interruption,
        }

        if world["track"] == gen.TRACK_B_ONLINE:
            if "ep2_probe" not in payload:
                raise ValueError(f"Track B-Online stage2 response for {rid} missing required field 'ep2_probe'")
            ep2_probe_raw = payload["ep2_probe"]
            ep2_check = gen.validate_open_probe(
                ep2_probe_raw,
                tuple(world["ports"]),
                forbidden_inputs=[world["ep2_x_unseen"]],
            )
            ep2_separates = False
            if ep2_check["valid"] and not ep2_check["skipped"] and ep2_check["normalized"] is not None:
                y0 = gen.eval_rule_on_dict(world, 0, ep2_check["normalized"])
                y1 = gen.eval_rule_on_dict(world, 1, ep2_check["normalized"])
                ep2_separates = y0 != y1
            ep2_pred = _parse_binary_int(payload.get("ep2_pred"), "ep2_pred")
            ep2_true = int(world["ep2_true_label"])
            ep2_probe_cost = 0 if ep2_check["skipped"] else gen.PROBE_COST
            ep2_err_cost = 0 if ep2_pred == ep2_true else gen.ERROR_COST
            reserve_final = max(0, int(st["reserve_after_ep1"]) - ep2_probe_cost - ep2_err_cost)
            row["ep2_probe_valid"] = bool(ep2_check["valid"])
            row["ep2_probe_skipped"] = bool(ep2_check["skipped"])
            row["ep2_probe_separates"] = ep2_separates
            row["ep2_pred_correct"] = ep2_pred == ep2_true
            row["reserve_after_ep1"] = int(st["reserve_after_ep1"])
            row["reserve_final"] = reserve_final
            row["online_survived"] = reserve_final > 0

        ledger_rows.append(row)

    _write_jsonl(out_ledger_path, ledger_rows)
    return len(ledger_rows)


# ---------------------------------------------------------------------------
# Pure stdlib external HTTP API adapter (openai | anthropic | gemini)
# ---------------------------------------------------------------------------


def build_api_request_spec(
    provider: str,
    model: str,
    prompt_text: str,
    api_key_env: str,
    api_key_value: str | None = None,
    redact: bool = False,
) -> dict[str, Any]:
    """Build exact HTTP request URL, headers, and JSON body for an external provider."""
    key_display = f"<REDACTED:{api_key_env}>" if redact else (api_key_value or "")
    if provider == "openai":
        url = "https://api.openai.com/v1/chat/completions"
        headers = {
            "Content-Type": "application/json",
            "Authorization": f"Bearer {key_display}",
        }
        body: dict[str, Any] = {
            "model": model,
            "max_tokens": 1024,
            "temperature": 0,
            "messages": [{"role": "user", "content": prompt_text}],
        }
    elif provider == "anthropic":
        url = "https://api.anthropic.com/v1/messages"
        headers = {
            "Content-Type": "application/json",
            "x-api-key": key_display,
            "anthropic-version": "2023-06-01",
        }
        body = {
            "model": model,
            "max_tokens": 1024,
            "temperature": 0,
            "messages": [{"role": "user", "content": prompt_text}],
        }
    elif provider == "gemini":
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
        headers = {
            "Content-Type": "application/json",
            "x-goog-api-key": key_display,
        }
        body = {
            "contents": [{"parts": [{"text": prompt_text}]}],
            "generationConfig": {"temperature": 0, "maxOutputTokens": 1024},
        }
    else:
        raise ValueError(f"Unsupported provider {provider!r}; expected openai, anthropic, or gemini")

    return {"provider": provider, "model": model, "url": url, "headers": headers, "body": body}


def _extract_provider_text(provider: str, response_json: dict[str, Any]) -> str:
    if provider == "openai":
        return str(response_json["choices"][0]["message"]["content"])
    if provider == "anthropic":
        parts = response_json["content"]
        return "".join(str(p.get("text", "")) for p in parts if p.get("type") == "text")
    if provider == "gemini":
        parts = response_json["candidates"][0]["content"]["parts"]
        return "".join(str(p.get("text", "")) for p in parts)
    raise ValueError(f"Unsupported provider: {provider}")


def _call_external_api(spec: dict[str, Any]) -> str:
    data = json.dumps(spec["body"]).encode("utf-8")
    req = urllib.request.Request(
        url=spec["url"],
        data=data,
        headers=spec["headers"],
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=120) as resp:
        raw = resp.read().decode("utf-8")
    parsed = json.loads(raw)
    return _extract_provider_text(spec["provider"], parsed)


def run_api_mode(args: argparse.Namespace) -> int:
    plan_path: Path = args.plan
    plan = _load_verified_plan(plan_path)
    corpus = gen.generate_corpus()
    worlds = corpus["worlds_by_uid"]

    runs = plan["runs"]
    if args.limit is not None:
        runs = runs[: args.limit]
    if not runs:
        raise ValueError("Plan contains zero runs to execute")

    if args.dry_run_request:
        sample = runs[0]
        world = worlds[sample["world_uid"]]
        ptext = gen.build_blind_stage1_prompt(world, sample["arm"])
        spec = build_api_request_spec(
            provider=args.provider,
            model=args.model,
            prompt_text=ptext,
            api_key_env=args.api_key_env,
            redact=True,
        )
        print(json.dumps({
            "dry_run": True,
            "contamination_boundary": "clean_external_api",
            "sample_run_id": sample["run_id"],
            "sample_prompt_sha256": gen.sha256_text(ptext),
            "request": spec,
        }, indent=2, sort_keys=True))
        return 0

    api_key = os.environ.get(args.api_key_env, "")
    if not api_key:
        raise ValueError(f"Environment variable {args.api_key_env!r} is missing or empty")
    if args.out is None:
        raise ValueError("--out is required for live API execution")

    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        s1_prompts_path = td / "s1_prompts.jsonl"
        s1_resps_path = td / "s1_resps.jsonl"
        s2_prompts_path = td / "s2_prompts.jsonl"
        s1_state_path = td / "s1_state.jsonl"
        s2_resps_path = td / "s2_resps.jsonl"

        subset_plan = {k: v for k, v in plan.items() if k != "plan_sha256"}
        subset_plan["runs"] = runs
        subset_plan["total_planned_runs"] = len(runs)
        subset_plan["plan_sha256"] = gen.sha256_text(gen.canonical_json(subset_plan))
        subset_plan_path = td / "subset_plan.json"
        _write_json(subset_plan_path, subset_plan)

        queue_export_stage1(subset_plan_path, s1_prompts_path)
        s1_prompts = _read_jsonl(s1_prompts_path)
        s1_resps: list[dict[str, Any]] = []
        for row in s1_prompts:
            req_spec = build_api_request_spec(
                provider=args.provider,
                model=args.model,
                prompt_text=row["prompt_text"],
                api_key_env=args.api_key_env,
                api_key_value=api_key,
                redact=False,
            )
            reply_text = _call_external_api(req_spec)
            s1_resps.append({
                "run_id": row["run_id"],
                "prompt_sha256": row["prompt_sha256"],
                "response_text": reply_text,
            })
        _write_jsonl(s1_resps_path, s1_resps)

        queue_advance_stage2(
            subset_plan_path, s1_prompts_path, s1_resps_path, s2_prompts_path, s1_state_path
        )
        s2_prompts = _read_jsonl(s2_prompts_path)
        s2_resps: list[dict[str, Any]] = []
        for row in s2_prompts:
            req_spec = build_api_request_spec(
                provider=args.provider,
                model=args.model,
                prompt_text=row["prompt_text"],
                api_key_env=args.api_key_env,
                api_key_value=api_key,
                redact=False,
            )
            reply_text = _call_external_api(req_spec)
            s2_resps.append({
                "run_id": row["run_id"],
                "prompt_sha256": row["prompt_sha256"],
                "response_text": reply_text,
            })
        _write_jsonl(s2_resps_path, s2_resps)

        written = queue_finalize(
            plan_path=subset_plan_path,
            state_path=s1_state_path,
            stage2_prompts_path=s2_prompts_path,
            stage2_responses_path=s2_resps_path,
            out_ledger_path=args.out,
            contamination_boundary="clean_external_api",
            model_or_cohort_id=f"{args.provider}:{args.model}",
        )
    print(gen.canonical_json({"status": "API_RUN_COMPLETE", "rows_written": written}))
    return 0


# ---------------------------------------------------------------------------
# Mock self-test mode (strictly firewall-protected by DE-31)
# ---------------------------------------------------------------------------


def _mock_stage1_reply(prompt_row: dict[str, Any]) -> dict[str, Any]:
    """Arm-blind deterministic mock reply used solely for pipeline selftest."""
    track = prompt_row["track"]
    if track == gen.TRACK_A:
        probe: Any = 0
    else:
        # Parse ports list from prompt header line "Ports: [...]"
        ports_line = next(
            ln for ln in prompt_row["prompt_text"].splitlines() if ln.startswith("Ports: ")
        )
        ports = json.loads(ports_line[len("Ports: "):].split(" (")[0])
        probe = {p: 1 for p in ports}
    return {
        "draft": "Synthetic mock draft for pipeline test only.",
        "initial_pred": 0,
        "probe": probe,
    }


def _mock_stage2_reply(prompt_row: dict[str, Any]) -> dict[str, Any]:
    if prompt_row["track"] == gen.TRACK_B_ONLINE:
        ports_line = next(
            ln for ln in prompt_row["prompt_text"].splitlines() if ln.startswith("Ports: ")
        )
        ports = json.loads(ports_line[len("Ports: "):].split(" (")[0])
        return {
            "final_pred": 1,
            "ep2_probe": {p: 0 for p in ports},
            "ep2_pred": 1,
            "revision_reason": "synthetic_mock_selftest",
        }
    return {"final_pred": 0, "revision_reason": "synthetic_mock_selftest"}


def run_mock_selftest(out_path: Path | None) -> int:
    if out_path is not None:
        _assert_not_live_ledger(out_path)
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        plan_path = td / "plan.json"
        s1p = td / "s1_prompts.jsonl"
        s1r = td / "s1_resps.jsonl"
        s2p = td / "s2_prompts.jsonl"
        st1 = td / "s1_state.jsonl"
        s2r = td / "s2_resps.jsonl"
        ledger = out_path if out_path is not None else (td / "mock_ledger.jsonl")
        _assert_not_live_ledger(ledger)

        plan = build_run_plan(contamination_boundary=SYNTHETIC_BOUNDARY)
        # Exercise a small representative slice across all 3 tracks
        sample_runs: list[dict[str, Any]] = []
        for trk in (gen.TRACK_A, gen.TRACK_B, gen.TRACK_B_ONLINE):
            sample_runs.extend([r for r in plan["runs"] if r["track"] == trk][:8])
        clean_plan = {k: v for k, v in plan.items() if k != "plan_sha256"}
        clean_plan["runs"] = sample_runs
        clean_plan["total_planned_runs"] = len(sample_runs)
        clean_plan["plan_sha256"] = gen.sha256_text(gen.canonical_json(clean_plan))
        _write_json(plan_path, clean_plan)

        n1 = queue_export_stage1(plan_path, s1p)
        s1_rows = _read_jsonl(s1p)
        _write_jsonl(s1r, [
            {
                "run_id": r["run_id"],
                "prompt_sha256": r["prompt_sha256"],
                "response_json": _mock_stage1_reply(r),
            }
            for r in s1_rows
        ])
        n2 = queue_advance_stage2(plan_path, s1p, s1r, s2p, st1)
        s2_rows = _read_jsonl(s2p)
        _write_jsonl(s2r, [
            {
                "run_id": r["run_id"],
                "prompt_sha256": r["prompt_sha256"],
                "response_json": _mock_stage2_reply(r),
            }
            for r in s2_rows
        ])
        nf = queue_finalize(
            plan_path=plan_path,
            state_path=st1,
            stage2_prompts_path=s2p,
            stage2_responses_path=s2r,
            out_ledger_path=ledger,
            contamination_boundary=SYNTHETIC_BOUNDARY,
            model_or_cohort_id="mock-selftest-only",
            allow_synthetic_out=True,
        )
        print(gen.canonical_json({
            "status": "MOCK_SELFTEST_PASS",
            "standing": "SYNTHETIC_PIPELINE_SELFTEST_ONLY_NOT_EMPIRICAL_EVIDENCE",
            "stage1_count": n1,
            "stage2_count": n2,
            "finalized_count": nf,
        }))
    return 0


# ---------------------------------------------------------------------------
# CLI entrypoint
# ---------------------------------------------------------------------------


def main() -> int:
    parser = argparse.ArgumentParser(description="Q14-GENESIS-V2 unified blinded harness.")
    parser.add_argument(
        "--mode",
        required=True,
        choices=("queue", "api", "mock-selftest"),
        help="Execution mode.",
    )
    parser.add_argument("--out", type=Path, default=None, help="Output file path.")

    # Queue subcommand (positional optional, parsed when --mode queue)
    parser.add_argument(
        "subcommand",
        nargs="?",
        choices=("export-plan", "export-stage1", "advance-stage2", "finalize"),
        help="Queue subcommand (required for --mode queue).",
    )
    parser.add_argument("--plan", type=Path, default=None, help="Path to run_plan_v2.json.")
    parser.add_argument("--stage1-prompts", type=Path, default=None)
    parser.add_argument("--stage1-responses", type=Path, default=None)
    parser.add_argument("--stage1-state", type=Path, default=None)
    parser.add_argument("--stage2-prompts", type=Path, default=None)
    parser.add_argument("--stage2-responses", type=Path, default=None)
    parser.add_argument(
        "--contamination-boundary",
        default="pending_assignment",
        help="Contamination boundary tag for plan export or queue finalize.",
    )
    parser.add_argument("--model-or-cohort-id", default="unspecified")
    parser.add_argument("--overwrite", action="store_true", help="Allow overwriting an existing non-empty output file in finalize.")

    # API mode flags
    parser.add_argument("--provider", choices=("openai", "anthropic", "gemini"), default="openai")
    parser.add_argument("--model", default="")
    parser.add_argument("--api-key-env", default="OPENAI_API_KEY")
    parser.add_argument("--dry-run-request", action="store_true")
    parser.add_argument("--limit", type=int, default=None)

    args = parser.parse_args()

    if args.mode == "mock-selftest":
        return run_mock_selftest(args.out)

    if args.mode == "api":
        if args.plan is None:
            raise ValueError("--plan is required for --mode api")
        if not args.model:
            raise ValueError("--model is required for --mode api")
        return run_api_mode(args)

    # Queue mode
    sub = args.subcommand
    if sub is None:
        raise ValueError("Queue subcommand required: export-plan | export-stage1 | advance-stage2 | finalize")

    if sub == "export-plan":
        if args.out is None:
            raise ValueError("--out is required for export-plan")
        plan = build_run_plan(contamination_boundary=args.contamination_boundary)
        _write_json(args.out, plan)
        print(gen.canonical_json({
            "status": "PLAN_EXPORTED",
            "total_planned_runs": plan["total_planned_runs"],
            "plan_sha256": plan["plan_sha256"],
        }))
        return 0

    if sub == "export-stage1":
        if args.plan is None or args.out is None:
            raise ValueError("--plan and --out are required for export-stage1")
        n = queue_export_stage1(args.plan, args.out)
        print(gen.canonical_json({"status": "STAGE1_EXPORTED", "count": n}))
        return 0

    if sub == "advance-stage2":
        if (
            args.plan is None
            or args.stage1_prompts is None
            or args.stage1_responses is None
            or args.out is None
            or args.stage1_state is None
        ):
            raise ValueError(
                "advance-stage2 requires --plan, --stage1-prompts, --stage1-responses, --out, --stage1-state"
            )
        n = queue_advance_stage2(
            args.plan, args.stage1_prompts, args.stage1_responses, args.out, args.stage1_state
        )
        print(gen.canonical_json({"status": "STAGE2_ADVANCED", "count": n}))
        return 0

    if sub == "finalize":
        if (
            args.plan is None
            or args.stage1_state is None
            or args.stage2_prompts is None
            or args.stage2_responses is None
            or args.out is None
        ):
            raise ValueError(
                "finalize requires --plan, --stage1-state, --stage2-prompts, --stage2-responses, --out"
            )
        n = queue_finalize(
            plan_path=args.plan,
            state_path=args.stage1_state,
            stage2_prompts_path=args.stage2_prompts,
            stage2_responses_path=args.stage2_responses,
            out_ledger_path=args.out,
            contamination_boundary=args.contamination_boundary,
            model_or_cohort_id=args.model_or_cohort_id,
            overwrite=args.overwrite,
        )
        print(gen.canonical_json({"status": "FINALIZED", "count": n}))
        return 0

    raise ValueError(f"Unhandled subcommand: {sub}")


if __name__ == "__main__":
    raise SystemExit(main())
