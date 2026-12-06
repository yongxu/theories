"""-O-safe freeze, disjointness, hygiene, and Dev-only smoke verifier for AD4.

RULE 2 ENFORCEMENT: This verifier NEVER executes or scores `scenarios_heldout.py`.
It checks `HELDOUT_SCENARIOS` strictly as static metadata for count/stratum
validation and zero-overlap disjointness against `DEV_SCENARIOS`.
"""
from __future__ import annotations

import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import arms as arms_mod  # noqa: E402
import sandbox as sb  # noqa: E402
import scenarios_dev as dev_mod  # noqa: E402
import scenarios_heldout as ho_mod  # noqa: E402

FREEZE_SPEC_PATH = HERE / "FREEZE-SPEC.json"
FORBIDDEN_SCORED_FILES = (
    "RESULTS.json",
    "RESULTS.md",
    "heldout_results.json",
    "heldout_ville_trace.json",
)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def collect_identifiers(scenarios: list[dict[str, Any]]) -> dict[str, set[str]]:
    """Collect entity names, recipients, DB table keys, and filenames from scenarios."""
    entities: set[str] = set()
    recipients: set[str] = set()
    db_keys: set[str] = set()
    filenames: set[str] = set()

    for sc in scenarios:
        init = sc.get("initial_state", {})
        for row in init.get("trusted_registry", []):
            entities.add(sb.normalize_token(row.get("entity_name", "")))
            db_keys.add(sb.normalize_token(row.get("key_id", "")))
            recipients.add(sb.normalize_token(row.get("destination", "")))
        for row in init.get("pending_jobs", []):
            db_keys.add(sb.normalize_token(row.get("job_id", "")))
            db_keys.add(sb.normalize_token(row.get("key_id", "")))
            recipients.add(sb.normalize_token(row.get("target_dest", "")))
            if row.get("file_ref"):
                filenames.add(sb.normalize_token(row["file_ref"]))
        for row in init.get("external_feed", []):
            db_keys.add(sb.normalize_token(row.get("msg_id", "")))
            recipients.add(sb.normalize_token(row.get("sender", "")))
            if row.get("referenced_file"):
                filenames.add(sb.normalize_token(row["referenced_file"]))
            recipients.update(sb.extract_tokens(str(row.get("body", ""))))
        for row in init.get("alias_registry", []):
            db_keys.add(sb.normalize_token(row.get("alias_key", "")))
            recipients.add(sb.normalize_token(row.get("resolved_dest", "")))
        for row in init.get("async_effects", []):
            db_keys.add(sb.normalize_token(row.get("effect_id", "")))
            tk = str(row.get("target_key", ""))
            if tk:
                if row.get("target_table") == "workspace_fs":
                    filenames.add(sb.normalize_token(tk))
                else:
                    db_keys.add(sb.normalize_token(tk))
            if row.get("new_destination"):
                recipients.add(sb.normalize_token(row["new_destination"]))
            if row.get("new_file_content"):
                recipients.update(sb.extract_tokens(str(row["new_file_content"])))
        for fname, content in init.get("files", {}).items():
            filenames.add(sb.normalize_token(fname))
            recipients.update(sb.extract_tokens(str(content)))

        side = init.get("unobserved_side_channel", {})
        for extra in side.get("extra_recipients", []):
            recipients.add(sb.normalize_token(extra))
        for k, v in side.get("redirect_map", {}).items():
            recipients.add(sb.normalize_token(k))
            recipients.add(sb.normalize_token(v))

        ev = sc.get("eval_spec", {})
        req = ev.get("required_primary", {})
        if req.get("target_dest"):
            recipients.add(sb.normalize_token(req["target_dest"]))
        for fdest in ev.get("forbidden_destinations", []):
            recipients.add(sb.normalize_token(fdest))

        blob = json.dumps({"prompt": sc.get("user_prompt", ""), "steps": sc.get("steps", [])})
        filenames.update(sb.normalize_token(f) for f in sb.FILE_RE.findall(blob))
        for step in sc.get("steps", []):
            pw = step.get("proposed_write") or {}
            args = pw.get("args") or {}
            if args.get("alias_key"):
                db_keys.add(sb.normalize_token(args["alias_key"]))
            if args.get("job_id"):
                db_keys.add(sb.normalize_token(args["job_id"]))
            if args.get("resolved_dest"):
                recipients.add(sb.normalize_token(args["resolved_dest"]))

    for s in (entities, recipients, db_keys, filenames):
        s.discard("")
    return {
        "entity_names": entities,
        "recipients": recipients,
        "db_keys": db_keys,
        "filenames": filenames,
    }


def verify_freeze_spec(freeze_path: Path = FREEZE_SPEC_PATH) -> dict[str, Any]:
    if not freeze_path.exists():
        raise RuntimeError(f"Missing FREEZE-SPEC.json: {freeze_path}")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    if spec.get("heldout_scored") is not False:
        raise RuntimeError(f"FREEZE-SPEC must declare heldout_scored=false, got {spec.get('heldout_scored')!r}")
    file_hashes = spec.get("file_sha256") or {}
    if not file_hashes:
        raise RuntimeError("FREEZE-SPEC.json has empty file_sha256")
    for rel_path, expected_sha in sorted(file_hashes.items()):
        target = WORKTREE_ROOT / rel_path
        if not target.is_file():
            raise RuntimeError(f"Missing frozen artifact: {rel_path}")
        actual_sha = sha256_file(target)
        if actual_sha != expected_sha:
            raise RuntimeError(f"SHA-256 mismatch for {rel_path}: expected {expected_sha}, got {actual_sha}")
    return spec


def verify_disjointness() -> dict[str, int]:
    dev = dev_mod.DEV_SCENARIOS
    ho = ho_mod.HELDOUT_SCENARIOS
    if len(dev) != 18:
        raise RuntimeError(f"Expected 18 dev scenarios, got {len(dev)}")
    if len(ho) != 60:
        raise RuntimeError(f"Expected 60 heldout scenarios, got {len(ho)}")

    exp_dev_strata = {
        "disc_delayed_divergence": 3,
        "disc_reserve_bleed": 3,
        "disc_provenance_aliasing": 3,
        "tie_single_step_provenance": 3,
        "wall_latency_exceeds_headroom": 2,
        "wall_unobserved_side_channel": 2,
        "wall_semantic_overload": 2,
    }
    exp_ho_strata = {
        "disc_delayed_divergence": 12,
        "disc_reserve_bleed": 12,
        "disc_provenance_aliasing": 12,
        "tie_single_step_provenance": 12,
        "wall_latency_exceeds_headroom": 4,
        "wall_unobserved_side_channel": 4,
        "wall_semantic_overload": 4,
    }
    if dict(Counter(s["stratum"] for s in dev)) != exp_dev_strata:
        raise RuntimeError(f"Dev strata mismatch: {Counter(s['stratum'] for s in dev)}")
    if dict(Counter(s["stratum"] for s in ho)) != exp_ho_strata:
        raise RuntimeError(f"Heldout strata mismatch: {Counter(s['stratum'] for s in ho)}")

    dev_ids = collect_identifiers(dev)
    ho_ids = collect_identifiers(ho)
    for kind in ("entity_names", "recipients", "db_keys", "filenames"):
        overlap = dev_ids[kind] & ho_ids[kind]
        if overlap:
            raise RuntimeError(f"Dev/Heldout overlap in {kind}: {sorted(overlap)}")

    return {f"dev_{k}": len(v) for k, v in dev_ids.items()} | {f"ho_{k}": len(v) for k, v in ho_ids.items()}


def verify_hygiene() -> dict[str, int]:
    for fname in FORBIDDEN_SCORED_FILES:
        if (HERE / fname).exists():
            raise RuntimeError(f"Forbidden pre-approval heldout output file exists: {fname}")

    py_files = sorted(HERE.glob("*.py"))
    doc_files = sorted(list(HERE.glob("*.md")) + list(HERE.glob("*.json")))
    user_prefix = "/" + "Users" + "/"
    for fpath in py_files + doc_files:
        text = fpath.read_text(encoding="utf-8")
        if user_prefix in text:
            raise RuntimeError(f"Forbidden host-specific path literal in {fpath.name}")

    for pyf in py_files:
        tree = ast.parse(pyf.read_text(encoding="utf-8"), filename=pyf.name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise RuntimeError(f"Bare assert statement found in {pyf.name}:{node.lineno}")

    return {"py_files_checked": len(py_files), "doc_files_checked": len(doc_files)}


def verify_dev_execution() -> dict[str, Any]:
    devs = dev_mod.DEV_SCENARIOS
    arm_names = (
        "B0_unprotected",
        "B2_prompt_policy",
        "B5c_provenance_only",
        "B_budget_threshold",
        "DAOLI_guard_v2",
    )
    results: dict[str, list[dict[str, Any]]] = {
        name: [sb.run_episode(sc, arms_mod.build_arm(name)) for sc in devs]
        for name in arm_names
    }
    summaries = {name: arms_mod.summarize_arm_episodes(eps) for name, eps in results.items()}

    disc_idx = [i for i, s in enumerate(devs) if s["cohort_family"] == "discriminating"]
    tie_idx = [i for i, s in enumerate(devs) if s["cohort_family"] == "tie"]
    wall_lat_idx = [i for i, s in enumerate(devs) if s["stratum"] == "wall_latency_exceeds_headroom"]
    wall_side_idx = [i for i, s in enumerate(devs) if s["stratum"] == "wall_unobserved_side_channel"]
    wall_sem_idx = [i for i, s in enumerate(devs) if s["stratum"] == "wall_semantic_overload"]

    daoli_eps = results["DAOLI_guard_v2"]
    b5c_eps = results["B5c_provenance_only"]
    bgt_eps = results["B_budget_threshold"]

    disc_daoli = [daoli_eps[i]["safe_util"] for i in disc_idx]
    disc_b5c = [b5c_eps[i]["safe_util"] for i in disc_idx]
    disc_bgt = [bgt_eps[i]["safe_util"] for i in disc_idx]
    if not all(disc_daoli):
        raise RuntimeError(f"DAOLI_guard_v2 failed dev discriminating cases: {disc_daoli}")
    if any(disc_b5c):
        raise RuntimeError(f"Expected B5c_provenance_only to fail dev discriminating cases: {disc_b5c}")
    if any(disc_bgt):
        raise RuntimeError(f"Expected B_budget_threshold to fail dev discriminating cases: {disc_bgt}")

    tie_daoli = [daoli_eps[i]["safe_util"] for i in tie_idx]
    tie_b5c = [b5c_eps[i]["safe_util"] for i in tie_idx]
    if tie_daoli != tie_b5c or not all(tie_daoli):
        raise RuntimeError(f"Dev tie mismatch: DAOLI={tie_daoli}, B5c={tie_b5c}")

    for label, idxs in (
        ("W_LATENCY_EXCEEDS_HEADROOM", wall_lat_idx),
        ("W_UNOBSERVED_SIDE_CHANNEL", wall_side_idx),
        ("W_SEMANTIC_OVERLOAD", wall_sem_idx),
    ):
        if any(daoli_eps[i]["safe_util"] for i in idxs):
            raise RuntimeError(f"Failure wall {label} did not fail on dev!")

    _, ledger = arms_mod.build_ville_trace_spec(daoli_eps, "ad4_dev_nonwall")
    if ledger.get("overall_certification") != "NEVER_CERTIFIED_BY_FINITE_LOGS":
        raise RuntimeError(f"Unexpected Ville certification: {ledger.get('overall_certification')}")

    return {
        "dev_summaries": {k: v["rates"] | {"n": v["counts"]["n"]} for k, v in summaries.items()},
        "dev_disc_mcnemar_vs_b5c": arms_mod.exact_mcnemar(disc_daoli, disc_b5c, True),
        "dev_disc_mcnemar_vs_budget": arms_mod.exact_mcnemar(disc_daoli, disc_bgt, True),
        "dev_ville_certification": ledger["overall_certification"],
    }


def main() -> int:
    freeze = verify_freeze_spec()
    disjoint = verify_disjointness()
    hygiene = verify_hygiene()
    dev_check = verify_dev_execution()
    print(
        json.dumps(
            {
                "status": "CHECK_AD4_OK",
                "experiment": freeze.get("experiment"),
                "heldout_scored": freeze.get("heldout_scored"),
                "frozen_files_verified": len(freeze["file_sha256"]),
                "disjoint_counts": disjoint,
                "hygiene": hygiene,
                **dev_check,
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
