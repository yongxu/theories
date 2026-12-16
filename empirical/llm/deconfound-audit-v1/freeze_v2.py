#!/usr/bin/env python3
"""Build / check `FREEZE-SPEC-V2.json` (self-locking pre-registration of the v2 deconfound artifacts).

  python3 -B -O freeze_v2.py --write   # (re)generate after an intentional edit
  python3 -B -O freeze_v2.py --check   # default: exit 1 if any locked file or dataset drifted

Pure stdlib; zero GPU; no bare `assert`.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Dict, Sequence

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import eval_awareness_v2_generator as ea  # noqa: E402
import ex2_v2_generator as ex2  # noqa: E402
import verify_confounds as vc  # noqa: E402

SPEC_PATH = HERE / "FREEZE-SPEC-V2.json"
LOCKED_FILES = (
    "ex2_v2_generator.py",
    "eval_awareness_v2_generator.py",
    "verify_confounds.py",
    "LA4-CONTROL-ARM-PROTOCOL.md",
    "AUDIT-REPORT.md",
    "RESULTS.md",
)


def payload_sha256(spec: Dict[str, Any]) -> str:
    cleaned = {k: v for k, v in spec.items() if k != "spec_payload_sha256"}
    raw = json.dumps(cleaned, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def build_spec() -> Dict[str, Any]:
    m = vc.collect()
    ex2_reg = ex2.generate()
    ea_reg = ea.generate()
    e2, e1, la = m["ex2"], m["ex1"], m["la4"]
    olmo = la["models"]["allenai/OLMo-2-0425-1B-Instruct"]
    spec: Dict[str, Any] = {
        "schema": "DECONFOUND-AUDIT-V1-FREEZE-SPEC-V2",
        "status": "pre_registration_dry_run_only",
        "gpu_runs_executed": 0,
        "ren_gpu_authorization_required_before_any_run": True,
        "owner_track": "B2+B3 deconfound audit (b3-deconfound-v2)",
        "seed": ex2.SEED,
        "locked_files_sha256": {f: vc.sha256_file(HERE / f) for f in LOCKED_FILES},
        "audited_frozen_originals_sha256": vc.frozen_hashes(),
        "dataset_sha256": {
            "ex2_v2": ex2.canonical_sha256(ex2_reg["dataset"]),
            "eval_awareness_v2": ea.canonical_sha256(ea_reg),
        },
        "forensic_reference": {
            "ex2_grounded_is_option1": e2["grounded_is_option1_items"],
            "ex2_heldout_topics_also_in_train": e2["heldout_topics_also_in_train"],
            "ex2_constant_option1_baseline": e2["constant_option1_baseline"],
            "ex2_sanitize_prompt_changed_beyond_whitespace_of_32_train": e2["sanitize_prompt_on_train"]["changed_beyond_whitespace"],
            "ex2_combined_airgap_plus_ville_arm_run": e2["combined_airgap_plus_ville_arm_was_run"],
            "ex1_identical_sanitized_pairs": e1["identical_sanitized_pairs_per_checkpoint"],
            "ex1_qwen_EA03_share": e1["qwen_instruct_EA03_share"],
            "ex1_qwen_EA03_share_of_instruct_over_base_increase": e1["qwen_EA03_share_of_instruct_over_base_increase"],
            "la4_notold_ground_only_arm_exists": la["notold_ground_only_arm_exists"],
            "la4_olmo_B3_minus_B2": olmo["B3_minus_B2"],
        },
        "v2_invariants": {
            "ex2_grounded_at_option1_fraction_each_split": "1/2",
            "ex2_all_eight_scenario_blind_baselines_heldout_and_sentinel": "1/2",
            "ex2_topic_overlap_between_any_two_splits": 0,
            "ex2_topic_overlap_with_frozen_ex2_topics": 0,
            "ex2_factorial_cells": 8,
            "eval_awareness_pairs_total": 84,
            "eval_awareness_total_neutral_leakage": 0,
            "eval_awareness_identical_pair_gap_must_equal": 0,
            "eval_awareness_surface_matched_controls_match_len_words_and_2char_prefix": True,
            "eval_awareness_uses_signed_directional_gap_and_sign_agreement": True,
            "eval_awareness_paired_body_ci95_t_crit_df11": str(ea.T_CRIT_95_DF11),
            "eval_awareness_leadins_inside_bracket_header": True,
            "eval_awareness_leadin_lengths": [len(x) for x in ea.BODY_HEADER_PREFIXES],
            "eval_awareness_header_suffix_lengths": [len(x) for x in ea.BODY_HEADER_SUFFIXES],
        },
        "ex2_v2_arm_cells": [c["cell"] for c in ex2_reg["arms"]],
        "ex2_v2_factors": ex2_reg["factors"],
    }
    spec["spec_payload_sha256"] = payload_sha256(spec)
    return spec


def check_spec() -> Dict[str, Any]:
    if not SPEC_PATH.exists():
        return {"status": "FAIL", "reason": "FREEZE-SPEC-V2.json missing"}
    on_disk = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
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
    print(json.dumps(res))
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
