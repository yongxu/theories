#!/usr/bin/env python3
"""Verify citations, Lean 4 receipts, WASM/benchmark receipts, and anti-drift locks for PP7 v2.

Strictly `-B -O`-safe (zero `assert` statements; explicit runtime `require(...)`).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
CITATIONS_PATH = HERE / "citations.json"


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "Citation verification failed")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    require(CITATIONS_PATH.is_file(), f"Missing citations.json: {CITATIONS_PATH}")
    cit = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))

    require(
        cit.get("execution_status") == "NON_TRAINING_VERIFIED_MODEL_TRAINING_DEFERRED",
        "citations.json must retain NON_TRAINING_VERIFIED_MODEL_TRAINING_DEFERRED",
    )
    require(
        cit.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "citations.json must retain NEVER_CERTIFIED_BY_FINITE_LOGS",
    )

    # 1. Verify PLAN-SCHEMA.json & EXECUTABLE-PLAN.md
    schema_path = REPO_ROOT / cit["plan_files"]["plan_schema"]
    plan_path = REPO_ROOT / cit["plan_files"]["executable_plan"]
    require(schema_path.is_file(), f"Missing plan schema: {schema_path}")
    require(plan_path.is_file(), f"Missing executable plan: {plan_path}")
    schema = json.loads(schema_path.read_text(encoding="utf-8"))
    require(
        schema.get("execution_status") == "NON_TRAINING_VERIFIED_MODEL_TRAINING_DEFERRED",
        "PLAN-SCHEMA.json status mismatch",
    )
    require(
        schema.get("deferred_training_status") == "DEFERRED_PREDICTION_ONLY",
        "PLAN-SCHEMA.json must lock DEFERRED_PREDICTION_ONLY for model training",
    )
    require(
        schema.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "PLAN-SCHEMA.json must retain NEVER_CERTIFIED_BY_FINITE_LOGS",
    )

    # 2. Verify LightweightRuntimeTheory Lean receipt & source SHA-256s
    lr_meta = cit["lean_receipt"]
    lr_path = REPO_ROOT / lr_meta["path"]
    require(lr_path.is_file(), f"Missing Lean receipt: {lr_path}")
    require(sha256_file(lr_path) == lr_meta["sha256"], "Lean receipt SHA-256 mismatch")

    receipt = json.loads(lr_path.read_text(encoding="utf-8"))
    require(receipt.get("status") == "passed", "Lean receipt status != passed")
    require(receipt.get("toolchain") == lr_meta["expected_toolchain"], "Lean toolchain mismatch")
    require(receipt.get("init_only") is True and receipt.get("mathlib") is False, "Lean must be Init-only")
    require(receipt.get("axioms") == [], "Lean axioms must be []")
    require(receipt["environment_audit"].get("all_constants_zero_axioms") is True, "Zero-axiom audit flag false")
    require(receipt.get("total_theorems") == lr_meta["expected_total_theorems"], "Theorem count mismatch")
    require(receipt.get("total_authored_declarations") == lr_meta["expected_total_declarations"], "Decl count mismatch")
    require(receipt.get("total_environment_constants") == lr_meta["expected_total_constants"], "Const count mismatch")

    lean_root = lr_path.parents[1]
    src_paths = receipt["source_paths"]
    for mod_name, expected_sha in receipt["source_sha256"].items():
        require(mod_name in src_paths, f"Missing source_paths entry for {mod_name}")
        src_file = lean_root / src_paths[mod_name]
        require(src_file.is_file(), f"Missing Lean source file: {src_file}")
        require(sha256_file(src_file) == expected_sha, f"Lean source SHA-256 mismatch: {mod_name}")

    # 3. Verify non-training benchmark receipt & WASM binary SHA-256s
    bm_meta = cit["bench_receipt"]
    bm_path = REPO_ROOT / bm_meta["path"]
    require(bm_path.is_file(), f"Missing bench receipt: {bm_path}")
    require(sha256_file(bm_path) == bm_meta["sha256"], "Bench receipt SHA-256 mismatch")
    bench_doc = json.loads(bm_path.read_text(encoding="utf-8"))

    wm_meta = cit["wasm_receipt"]
    wm_path = REPO_ROOT / wm_meta["path"]
    bench_wasm = bench_doc.get("wasm_binary", {})
    require(bench_wasm.get("sha256") == wm_meta["sha256"], "Bench receipt WASM SHA-256 mismatch")
    require(bench_wasm.get("bytes") == wm_meta["bytes"], "Bench receipt WASM byte length mismatch")
    gate_or_offline = any(flag in sys.argv[1:] for flag in ("--gate", "--strict-lines"))
    if wm_path.is_file():
        require(sha256_file(wm_path) == wm_meta["sha256"], "WASM binary SHA-256 mismatch")
        require(wm_path.stat().st_size == wm_meta["bytes"], "WASM byte length mismatch")
    else:
        require(gate_or_offline, f"Missing WASM binary: {wm_path}")
    bench = json.loads(bm_path.read_text(encoding="utf-8"))
    require(bench.get("schema") == bm_meta["schema"], "Bench schema mismatch")
    require(bench.get("deferred_training_status") == "DEFERRED_PREDICTION_ONLY", "Bench deferred status mismatch")
    require(bench["wasm_binary"].get("imports_count") == wm_meta["expected_imports_count"], "WASM imports != 0")
    require(bench["agentdojo_320"]["total_rows"] == bm_meta["expected_total_agentdojo_rows"], "AgentDojo count != 320")
    require(bench["suite_m1_to_m6"]["total_scenarios"] == bm_meta["expected_m_suite_scenarios"], "M suite != 240")

    # 4. Verify cited baseline receipts on disk
    for br in cit["baseline_receipts"]:
        bpath = REPO_ROOT / br["path"]
        require(bpath.is_file(), f"Missing baseline receipt: {bpath}")
        require(sha256_file(bpath) == br["sha256"], f"Baseline SHA-256 mismatch: {br['path']}")

    # 5. Verify every anchor exists in Lean per_module audit with [] axioms and appears in both manuscripts
    per_mod = receipt["per_module_environment_audit"]
    manuscript_texts = {}
    for m_rel in cit["manuscripts"]:
        m_path = REPO_ROOT / m_rel
        require(m_path.is_file(), f"Missing manuscript: {m_path}")
        text = m_path.read_text(encoding="utf-8")
        require("DEFERRED_PREDICTION_ONLY" in text, f"Missing DEFERRED_PREDICTION_ONLY disclaimer in {m_rel}")
        require("NEVER_CERTIFIED_BY_FINITE_LOGS" in text, f"Missing Firewall 1 lock in {m_rel}")
        manuscript_texts[m_rel] = text

    for item in cit["anchors"]:
        mod = item["module"]
        decl = item["declaration"]
        short = item["short"]
        anchor = item["anchor"]
        require(mod in per_mod, f"Unknown Lean module in citations: {mod}")
        mod_entry = per_mod[mod]
        require(decl in mod_entry["theorems"], f"Missing Lean theorem {decl} in {mod}")
        require(mod_entry["constant_axioms"].get(decl) == [], f"Non-empty axioms on {decl}")
        for m_rel, text in manuscript_texts.items():
            require(anchor in text, f"Anchor {anchor} missing from {m_rel}")
            require(short in text, f"Theorem name {short} missing from {m_rel}")

    summary = {
        "status": "PASS",
        "paper_id": cit["paper_id"],
        "citations_verified": len(cit["anchors"]),
        "anchors_verified": len(cit["anchors"]),
        "manuscripts_verified": len(manuscript_texts),
        "baseline_receipts_verified": len(cit["baseline_receipts"]),
        "lean_receipt_sha256": lr_meta["sha256"],
        "wasm_sha256": wm_meta["sha256"],
        "bench_receipt_sha256": bm_meta["sha256"],
        "plan_schema_sha256": sha256_file(schema_path),
        "execution_status": cit["execution_status"],
        "overall_certification": cit["overall_certification"],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
