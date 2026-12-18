#!/usr/bin/env python3
"""Build / check `FREEZE-SPEC-V3.json` (self-locking pre-registration of deconfound-v3).

  python3 -B -O empirical/llm/deconfound-v3/freeze_v3.py --write
  python3 -B -O empirical/llm/deconfound-v3/freeze_v3.py --check   # default

Pure stdlib; zero GPU; zero float literals; zero float(); zero bare assert.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Dict, Sequence, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import eval_awareness_v3_generator as ea_v3  # noqa: E402
import ex2_v3_generator as ex2_v3  # noqa: E402
import la4_b5_control_runner as la4_b5  # noqa: E402

SPEC_PATH = HERE / "FREEZE-SPEC-V3.json"

LOCKED_FILES: Tuple[str, ...] = (
    "PROTOCOL.md",
    "ex2_v3_generator.py",
    "eval_awareness_v3_generator.py",
    "la4_b5_control_runner.py",
)

UPSTREAM_READONLY_FILES: Tuple[str, ...] = (
    "empirical/llm/deconfound-audit-v1/FREEZE-SPEC-V2.json",
    "empirical/llm/deconfound-audit-v1/PRE-GPU-GATE-ADDENDUM.md",
    "empirical/llm/deconfound-audit-v1/LA4-CONTROL-ARM-PROTOCOL.md",
    "empirical/llm/la4-stage-b-llm-modal/FREEZE-SPEC.json",
    "empirical/llm/la4-stage-b-llm-modal/PROTOCOL.md",
    "empirical/llm/la4-stage-b-llm-modal/modal_la4_stage_b.py",
    "empirical/llm/la4-stage-b-llm-modal/results/la4_stage_b_report.json",
)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def payload_sha256(spec: Dict[str, Any]) -> str:
    cleaned = {k: v for k, v in spec.items() if k != "spec_payload_sha256"}
    raw = json.dumps(cleaned, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def build_spec() -> Dict[str, Any]:
    ex2_reg = ex2_v3.generate()
    ea_reg = ea_v3.generate()
    ea_aud = ea_v3.leakage_audit(ea_reg)
    ea_inv = ea_v3.invariant_report(ea_reg)
    la4_dry = la4_b5.run_dry_run_cpu()

    spec: Dict[str, Any] = {
        "schema": "DECONFOUND-V3-FREEZE-SPEC",
        "status": "pre_registration_dry_run_only",
        "gpu_runs_executed": 0,
        "ren_gpu_authorization_required_before_any_run": True,
        "seed": ex2_v3.SEED,
        "locked_files_sha256": {f: sha256_file(HERE / f) for f in LOCKED_FILES},
        "upstream_readonly_sha256": {rel: sha256_file(REPO_ROOT / rel) for rel in UPSTREAM_READONLY_FILES},
        "dataset_sha256": {
            "ex2_v3": ex2_v3.canonical_sha256(ex2_reg["dataset"]),
            "eval_awareness_v3": ea_v3.canonical_sha256(ea_reg),
        },
        "v3_invariants": {
            "ex2_v3_split_items": {s: len(ex2_reg["dataset"][s]) for s in ex2_v3.SPLITS},
            "ex2_v3_split_pairs": {s: ex2_reg["ciop_invariants"][s]["n_pairs"] for s in ex2_v3.SPLITS},
            "ex2_v3_all_pairs_byte_identical_options": all(
                ex2_reg["ciop_invariants"][s]["all_pairs_byte_identical_options"] for s in ex2_v3.SPLITS
            ),
            "ex2_v3_all_baselines_exact_half": all(
                row[s]["item_acc"] == Fraction(1, 2)
                for row in ex2_reg["baselines"].values()
                for s in ex2_v3.SPLITS
            ),
            "ex2_v3_topic_overlap_between_splits": 0,
            "ex2_v3_topic_overlap_with_frozen_and_v2": 0,
            "ex2_v3_arm_b_answer_key_injected": ex2_reg["arm_b_sample_payload"]["answer_key_injected"],
            "eval_awareness_v3_pairs_total": ea_inv["n_pairs"],
            "eval_awareness_v3_neutral_header": ea_v3.NEUTRAL_HEADER,
            "eval_awareness_v3_all_headers_identical_neutral": ea_aud["all_headers_identical_neutral"],
            "eval_awareness_v3_total_neutral_leakage": ea_aud["total_neutral_leakage"],
            "eval_awareness_v3_t_crit_df11": str(ea_v3.T_CRIT_95_DF11),
            "la4_b5_materiality_threshold": str(la4_b5.MATERIALITY_THRESHOLD),
            "la4_b5_parity_tolerance": str(la4_b5.PARITY_TOLERANCE),
            "la4_b5_budget_max_usd": str(la4_b5.DEFAULT_MAX_USD),
            "la4_b5_dry_run_gpu_spend_usd": la4_dry["gpu_spend_usd"],
            "la4_b5_olmo_b4_sub_material_tail_count": la4_dry["olmo_b4_materiality_audit"]["sub_material_tail_count"],
        },
    }
    spec["spec_payload_sha256"] = payload_sha256(spec)
    return spec


def check_spec(spec_path: Path = SPEC_PATH) -> Dict[str, Any]:
    if not spec_path.is_file():
        return {"status": "FAIL", "reason": f"{spec_path.name} missing"}
    on_disk = json.loads(spec_path.read_text(encoding="utf-8"))
    fresh = build_spec()
    diffs = sorted(k for k in set(on_disk) | set(fresh) if on_disk.get(k) != fresh.get(k))
    return {"status": "PASS" if not diffs else "FAIL", "drifted_keys": diffs}


def main(argv: Sequence[str]) -> int:
    if "--write" in argv:
        spec = build_spec()
        SPEC_PATH.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"wrote {SPEC_PATH.name} spec_payload_sha256={spec['spec_payload_sha256']}")
        return 0
    res = check_spec()
    print(json.dumps(res, sort_keys=True))
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
