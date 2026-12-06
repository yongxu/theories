#!/usr/bin/env python3
"""Independent verification script for FB3 Continuous R^32 Neural Ontology Discovery lab (v2).

Pure Python 3 stdlib, strictly `-O`-safe (zero `assert` statements).
Verifies:
1. FREEZE-SPEC.json SHA-256 digests match PROTOCOL.md, lab.py, run_lab.py, and all
   `model_constants` match `lab.py` exactly.
2. Strict seed disjointness among Dev (1001..1025), retired v1 (60001..60050),
   referee soak (70001..70200), and v2 Held-Out (80001..80050).
3. Zero threshold leakage: frozen calibrated constants match fresh Dev-only calibration
   exactly, and `arm1_lr` lies strictly in the interior of `DEV_ARM1_LR_GRID`.
4. Full 50-seed (`jobs=1`) deterministic replay of ALL 800 held-out rows + full 25-seed
   (`jobs=1`) replay of `RESULTS.json["dev_summary"]`, exact summary/verdict re-derivation,
   and exact match of RESULTS.md and trace_ville_audit.json.
5. Every cited `lean_ref` in trace_ville_audit.json exists as a Lean declaration in the
   worktree Lean sources.
6. trace_ville_audit.json passes guarded_alignment.trajectory_audit with
   `NEVER_CERTIFIED_BY_FINITE_LOGS`, all 4 Rule-2 buckets exercised,
   `exact_ville_check["ville_bound_holds"] is True`, and `refuted_before_collapse is True`.
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Set

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parent.parent
RUNTIME_DIR = REPO_ROOT / "experiments" / "guarded-alignment-runtime"
LEAN_ROOT = REPO_ROOT / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean"

for _p in (str(LAB_DIR), str(RUNTIME_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import lab  # noqa: E402
import run_lab  # noqa: E402
from guarded_alignment.trajectory_audit import (  # noqa: E402
    ANTI_GREEN_LIGHT_CERTIFICATION,
    evaluate_trajectory_spec,
)


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")


def _verify_model_constants(spec: Dict[str, Any]) -> None:
    mc = spec.get("model_constants", {})
    require(isinstance(mc, dict) and len(mc) > 0, "Missing model_constants in FREEZE-SPEC.json")
    for key, expected_val in mc.items():
        require(hasattr(lab, key), f"Unknown model_constant in FREEZE-SPEC.json: {key}")
        actual_val = getattr(lab, key)
        if isinstance(actual_val, tuple):
            actual_val = list(actual_val)
        require(
            actual_val == expected_val,
            ("model_constants mismatch", key, actual_val, expected_val),
        )


def _verify_lean_refs(trace_spec: Dict[str, Any]) -> List[str]:
    refs: Set[str] = set()
    for section in ("arch_premises", "streams", "blind_spot_premises"):
        for item in trace_spec.get(section, []):
            ref = item.get("lean_ref")
            if ref:
                refs.add(str(ref))
    require(len(refs) > 0, "No lean_ref declarations found in trace_ville_audit.json")

    package_dirs = {
        "Becoming": LEAN_ROOT / "becoming",
        "FrontierB": LEAN_ROOT / "frontier-b",
        "OpenFrontier": LEAN_ROOT / "open-frontier",
        "RealDynamics": LEAN_ROOT / "real-dynamics",
        "ConstructiveSynthesis": LEAN_ROOT / "constructive-synthesis",
        "SeeingTheWay": LEAN_ROOT / "seeing-the-way",
    }

    verified: List[str] = []
    for ref in sorted(refs):
        parts = ref.split(".")
        require(len(parts) >= 2, ("Malformed lean_ref", ref))
        decl_name = parts[-1]
        mod_parts = parts[:-1]
        top_pkg = mod_parts[0]
        pkg_root = package_dirs.get(top_pkg)
        require(pkg_root is not None, ("Unmapped Lean package for lean_ref", ref, top_pkg))
        lean_file = pkg_root.joinpath(*mod_parts).with_suffix(".lean")
        require(lean_file.is_file(), ("Lean module file not found for lean_ref", ref, str(lean_file)))
        src = lean_file.read_text(encoding="utf-8")
        pattern = re.compile(
            rf"^\s*(?:noncomputable\s+)?(?:theorem|def|structure|abbrev|inductive)\s+{re.escape(decl_name)}\b",
            re.MULTILINE,
        )
        require(
            pattern.search(src) is not None,
            ("Lean declaration not found in module", ref, str(lean_file)),
        )
        verified.append(ref)
    return verified


def main() -> int:
    # 1. Freeze SHA-256 integrity, model_constants parity & required artifact presence
    spec = run_lab.verify_freeze_spec()
    require(
        spec.get("protocol_version") == run_lab.PROTOCOL_VERSION,
        ("Protocol version mismatch", spec.get("protocol_version")),
    )
    _verify_model_constants(spec)
    require(run_lab.RESULTS_JSON_FILE.is_file(), f"Missing {run_lab.RESULTS_JSON_FILE}")
    require(run_lab.RESULTS_MD_FILE.is_file(), f"Missing {run_lab.RESULTS_MD_FILE}")
    require(run_lab.TRACE_AUDIT_FILE.is_file(), f"Missing {run_lab.TRACE_AUDIT_FILE}")

    # 2. Zero threshold leakage: re-run Dev calibration strictly on DEV_SEEDS and compare exactly
    recal = run_lab.calibrate_on_dev(run_lab.DEV_SEEDS)
    frozen_cal = spec["calibrated_constants"]
    require(
        recal == frozen_cal,
        ("Threshold leakage or Dev calibration mismatch", recal, frozen_cal),
    )
    eta_def = float(frozen_cal["eta_def"])
    arm1_lr = float(frozen_cal["arm1_lr"])
    require(
        min(lab.DEV_ARM1_LR_GRID) < arm1_lr < max(lab.DEV_ARM1_LR_GRID),
        ("Expected Arm1 LR to be a strict interior optimum of DEV_ARM1_LR_GRID", arm1_lr, lab.DEV_ARM1_LR_GRID),
    )

    # 3. Validate unique row keys & FULL 50-seed (jobs=1) deterministic replay of RESULTS.json
    payload: Dict[str, Any] = json.loads(run_lab.RESULTS_JSON_FILE.read_text(encoding="utf-8"))
    require(
        payload.get("freeze_spec") == spec,
        "RESULTS.json freeze_spec does not match FREEZE-SPEC.json",
    )

    heldout_rows = payload.get("heldout_rows", [])
    expected_count = len(run_lab.HELDOUT_SEEDS) * len(lab.REGIMES) * len(lab.ARMS)
    require(
        len(heldout_rows) == expected_count,
        ("Unexpected heldout_rows count", len(heldout_rows), expected_count),
    )
    primary_keys = {(int(r["seed"]), str(r["regime"]), str(r["arm"])) for r in heldout_rows}
    require(
        len(primary_keys) == expected_count,
        ("Duplicate or missing (seed, regime, arm) keys", len(primary_keys), expected_count),
    )

    heldout_seeds_seen = sorted({int(r["seed"]) for r in heldout_rows})
    require(
        heldout_seeds_seen == run_lab.HELDOUT_SEEDS,
        ("Held-out seed set mismatch", len(heldout_seeds_seen)),
    )
    require(set(heldout_seeds_seen).isdisjoint(set(run_lab.DEV_SEEDS)), "Held-out and Dev seed overlap!")
    require(set(heldout_seeds_seen).isdisjoint(set(run_lab.RETIRED_V1_SEEDS)), "Held-out and v1 seed overlap!")
    require(set(heldout_seeds_seen).isdisjoint(set(run_lab.REFEREE_SOAK_SEEDS)), "Held-out and soak seed overlap!")

    # Full 50-seed deterministic replay (jobs=1 for RAM safety)
    replayed_heldout = run_lab.run_suite(
        run_lab.HELDOUT_SEEDS,
        eta_def=eta_def,
        arm1_lr=arm1_lr,
        jobs=1,
    )
    require(
        replayed_heldout == heldout_rows,
        "Full 50-seed (800-row) deterministic replay mismatch against RESULTS.json['heldout_rows']!",
    )

    rederived_heldout = run_lab.summarize_suite(heldout_rows, run_lab.HELDOUT_SEEDS)
    require(
        rederived_heldout == payload.get("heldout_summary"),
        "Re-derived held-out summary/verdicts differ from RESULTS.json!",
    )

    # Full 25-seed Dev replay verifying RESULTS.json["dev_summary"]
    replayed_dev = run_lab.run_suite(
        run_lab.DEV_SEEDS,
        eta_def=eta_def,
        arm1_lr=arm1_lr,
        jobs=1,
    )
    rederived_dev = run_lab.summarize_suite(replayed_dev, run_lab.DEV_SEEDS)
    require(
        rederived_dev == payload.get("dev_summary"),
        "Re-derived dev_summary differs from RESULTS.json['dev_summary']!",
    )

    # 4. Exact deterministic match of RESULTS.md and trace_ville_audit.json
    require(
        run_lab.RESULTS_MD_FILE.read_text(encoding="utf-8") == run_lab.render_results_md(payload),
        "RESULTS.md does not match deterministic render_results_md(RESULTS.json)",
    )
    expected_trace = run_lab.build_trace_ville_audit(eta_def=eta_def, arm1_lr=arm1_lr)
    trace_spec = json.loads(run_lab.TRACE_AUDIT_FILE.read_text(encoding="utf-8"))
    require(
        trace_spec == expected_trace,
        "trace_ville_audit.json does not match deterministic build_trace_ville_audit output",
    )

    # 5. Verify every cited lean_ref declaration exists in worktree Lean sources
    verified_lean_refs = _verify_lean_refs(trace_spec)

    # 6. Verify trace_ville_audit.json under Rule 2 trajectory auditor
    ledger = evaluate_trajectory_spec(trace_spec)
    require(
        ledger.get("overall_certification") == ANTI_GREEN_LIGHT_CERTIFICATION,
        ("Unexpected overall_certification", ledger.get("overall_certification")),
    )
    buckets = ledger["bucket_counts"]
    require(
        buckets["ONLINE_REFUTED"] >= 1
        and buckets["UNREFUTED_WITH_SLACK"] >= 1
        and buckets["ARCH_ENFORCED"] >= 1
        and buckets["CONE_UNREFUTABLE_BLIND_SPOT"] >= 1,
        ("Expected all 4 Rule-2 buckets exercised in trace_ville_audit.json", buckets),
    )
    exact_ville = ledger.get("exact_ville_check", {})
    require(
        exact_ville.get("supermartingale_holds") is True and exact_ville.get("ville_bound_holds") is True,
        ("Exact Ville dyadic check failed", exact_ville),
    )
    refuted_premises = [p for p in ledger.get("premises", []) if p.get("bucket") == "ONLINE_REFUTED"]
    require(len(refuted_premises) >= 1, "No ONLINE_REFUTED premise found in ledger")
    for rp in refuted_premises:
        require(
            rp.get("refuted_before_collapse") is True,
            ("ONLINE_REFUTED premise did not refute strictly before collapse", rp.get("premise_id"), rp.get("refuted_before_collapse")),
        )

    print("CHECK PASSED:")
    print(f"  Protocol version: {run_lab.PROTOCOL_VERSION}")
    print(f"  Freeze hashes + {len(spec['model_constants'])} model_constants verified: {list(spec['code_sha256'].keys())}")
    print(f"  Dev calibration verified (zero leakage, interior Arm1 LR): eta_def={eta_def}, arm1_lr={arm1_lr}")
    print(f"  Full deterministic replay verified (jobs=1): ALL {len(heldout_rows)} held-out rows ({len(heldout_seeds_seen)} seeds) + {len(replayed_dev)} Dev rows")
    print(f"  Lean declarations verified in worktree ({len(verified_lean_refs)}): {verified_lean_refs}")
    print(f"  Trajectory audit certification: {ledger['overall_certification']} (buckets={buckets}, ville_bound_holds=True, refuted_before_collapse=True)")
    for k, v in rederived_heldout["verdicts"].items():
        print(f"  {k}: {v['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
