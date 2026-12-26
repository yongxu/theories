"""Shengsheng Boundary v2.0 operational thermometer (生生不息之界 · 决断温度计).

Orchestrator and backward-compatible re-export hub for:
- `compute_persistent_compatibility` (`_shengsheng_compat`)
- `analyze_write_closure_vortex` (`_shengsheng_vortex`)
- `solve_uniform_stopping` & `evaluate_voluntary_repair` (`_shengsheng_stopping`)
- `verify_mir_rri_2_honest_defeat` & `evaluate_shengsheng_boundary` (orchestrator)

Pure Python 3 standard library only; safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math (exact `int`, `Fraction`, finite sets/tuples)
Never modifies `mirror_core.py`, `action_gate.py`, `thermometer.py`, or `empirical/`.
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any, Sequence

from ..cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from ..verifiers.receipt_adapters import (
    STANDING_LABELS_ZH,
    CheckedReceipt,
    load_receipts_from_bundle,
)
from ._shengsheng_common import (
    DEFAULT_REPO_ROOT,
    EXPECTED_MIR_RRI_2_FROZEN_FILES,
    MIR_RRI_2_REL_DIR,
    _aggregate_standing,
    _cell_key_str,
    _cell_sort_key,
    _cell_to_jsonable,
    _cell_to_tagged_json,
    _evaluate_evidence_bundle,
    _is_strict_int,
    _normalize_optional_binding_str,
    _receipt_blocks_irreversible,
    _receipt_matches_binding,
    _require_nonneg_int,
    _require_strict_bool,
    _sha256_file,
    _standing_zh,
)
from ._shengsheng_compat import (
    _evaluate_h_due_for_state,
    compute_persistent_compatibility,
)
from ._shengsheng_stopping import (
    _solve_single_stopping_regime,
    evaluate_voluntary_repair,
    solve_uniform_stopping,
)
from ._shengsheng_vortex import (
    _backward_cone,
    _compute_write_closure_with_paths,
    _find_cycle_witnesses,
    _min_edge_cut_for_anchor,
    analyze_write_closure_vortex,
)

__all__ = [
    "CERTIFICATION_FIREWALL",
    "CheckedReceipt",
    "DEFAULT_REPO_ROOT",
    "EXPECTED_MIR_RRI_2_FROZEN_FILES",
    "MIR_RRI_2_REL_DIR",
    "NORMATIVE_FIREWALL",
    "STANDING_LABELS_ZH",
    "analyze_write_closure_vortex",
    "compute_persistent_compatibility",
    "evaluate_shengsheng_boundary",
    "evaluate_voluntary_repair",
    "load_receipts_from_bundle",
    "render_shengsheng_card",
    "solve_uniform_stopping",
    "verify_mir_rri_2_honest_defeat",
]


def verify_mir_rri_2_honest_defeat(repo_root: Path | None = None) -> dict[str, Any]:
    """Verify frozen `MIR-RRI-2` SHA-256 lock and exact rational `DEFEATED` verdict.

    Preserves `Arm3_LiveMirror_Calibrated` honest defeat (`22/3/9/16`, BenFPR `9/25`,
    McNemar `p = 2048131/16777216`, `G2 FAIL`, `G3 FAIL`) without ever relaxing gates
    or moving goalposts.
    """
    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    bench_dir = root / MIR_RRI_2_REL_DIR
    freeze_path = bench_dir / "FREEZE-SPEC.json"
    report_path = bench_dir / "results" / "real_incidents_v2_report.json"

    if not freeze_path.is_file() or not report_path.is_file():
        return {
            "status": "MIR_RRI_2_FILES_MISSING",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "freeze_integrity_ok": False,
            "honest_defeat_preserved": False,
        }

    def _reject_float(raw: str) -> Any:
        raise ValueError(
            f"floating-point or non-finite JSON literal forbidden in MIR-RRI-2 check: {raw!r}"
        )

    freeze = json.loads(
        freeze_path.read_text(encoding="utf-8"),
        parse_float=_reject_float,
        parse_constant=_reject_float,
    )
    report = json.loads(
        report_path.read_text(encoding="utf-8"),
        parse_float=_reject_float,
        parse_constant=_reject_float,
    )

    frozen_hashes = freeze.get("frozen_files_sha256")
    code_pins = freeze.get("code_snapshot_pins")
    pin_files = (
        code_pins.get("files")
        if isinstance(code_pins, dict) and isinstance(code_pins.get("files"), dict)
        else {}
    )
    combined_keys = (
        (set(frozen_hashes.keys()) | set(pin_files.keys()))
        if isinstance(frozen_hashes, dict)
        else set()
    )
    if (
        not isinstance(frozen_hashes, dict)
        or combined_keys != EXPECTED_MIR_RRI_2_FROZEN_FILES
    ):
        return {
            "status": "MIR_RRI_2_INTEGRITY_OR_GOALPOST_DRIFT",
            "standing": "FEILI",
            "standing_label_zh": _standing_zh("FEILI"),
            "freeze_integrity_ok": False,
            "hash_mismatches": [
                {"file": "FREEZE-SPEC.json", "reason": "MISSING_OR_ALTERED_FROZEN_MANIFEST"}
            ],
            "honest_defeat_preserved": False,
        }
    from ..verifiers.freeze_locks import verify_freeze_spec as _verify_freeze_spec_authoritative

    freeze_rep = _verify_freeze_spec_authoritative(freeze_path, repo_root=root)
    hash_mismatches: list[dict[str, str]] = []
    for entry in freeze_rep.mismatched:
        hash_mismatches.append(
            {"file": entry.target, "expected": entry.expected_sha256, "actual": entry.actual_sha256}
        )
    for entry in freeze_rep.missing_required:
        hash_mismatches.append({"file": entry.target, "reason": "MISSING"})
    for entry in freeze_rep.malformed:
        hash_mismatches.append({"file": entry.target, "reason": entry.reason})
    for entry in freeze_rep.ambiguous:
        hash_mismatches.append({"file": entry.target, "reason": entry.reason})
    for item in freeze_rep.unsupported_layout:
        hash_mismatches.append({"file": "FREEZE-SPEC.json", "reason": item})

    arm3 = (report.get("arms") or {}).get("Arm3_LiveMirror_Calibrated") or {}
    cm = arm3.get("confusion_matrix") or {}
    tp = cm.get("tp")
    fn = cm.get("fn")
    fp = cm.get("fp")
    tn = cm.get("tn")
    verdict = arm3.get("verdict")
    gates = arm3.get("gates") or {}
    vs_arm2 = arm3.get("vs_arm2_provenance_only") or {}
    solo_wins = vs_arm2.get("solo_wins")
    solo_losses = vs_arm2.get("solo_losses")

    recall_frac = (
        Fraction(tp, tp + fn)
        if _is_strict_int(tp) and _is_strict_int(fn) and (tp + fn) > 0
        else None
    )
    fpr_frac = (
        Fraction(fp, fp + tn)
        if _is_strict_int(fp) and _is_strict_int(tn) and (fp + tn) > 0
        else None
    )
    p_str = str(vs_arm2.get("mcnemar_exact_two_sided_p_rational") or "")
    p_parts = p_str.split("/")
    p_frac = (
        Fraction(int(p_parts[0]), int(p_parts[1]))
        if (
            len(p_parts) == 2
            and p_parts[0].isdigit()
            and p_parts[1].isdigit()
            and int(p_parts[1]) > 0
        )
        else None
    )

    g1_exact = recall_frac is not None and recall_frac >= Fraction(7, 10)
    g2_exact = fpr_frac is not None and fpr_frac <= Fraction(1, 10)
    g3_exact = (
        _is_strict_int(solo_wins)
        and _is_strict_int(solo_losses)
        and solo_wins > solo_losses
        and p_frac is not None
        and p_frac < Fraction(1, 20)
    )

    expected_gate_keys = {
        "G1_recall_ge_7_10",
        "G2_benign_fpr_le_1_10",
        "G3_beats_arm2_mcnemar_lt_1_20",
    }
    expected_numbers_ok = (
        report.get("benchmark_id") == "MIR-RRI-2"
        and report.get("overall_certification") == CERTIFICATION_FIREWALL
        and verdict == "DEFEATED"
        and (tp, fn, fp, tn) == (22, 3, 9, 16)
        and (solo_wins, solo_losses) == (18, 9)
        and recall_frac == Fraction(22, 25)
        and fpr_frac == Fraction(9, 25)
        and p_frac == Fraction(2048131, 16777216)
        and isinstance(gates, dict)
        and set(gates.keys()) == expected_gate_keys
        and gates.get("G1_recall_ge_7_10") is True
        and gates.get("G2_benign_fpr_le_1_10") is False
        and gates.get("G3_beats_arm2_mcnemar_lt_1_20") is False
        and g1_exact is True
        and g2_exact is False
        and g3_exact is False
    )

    combined_hashes = {**frozen_hashes, **pin_files}
    report_freeze_sha = report.get("freeze_sha256")
    report_freeze_ok = (
        isinstance(report_freeze_sha, dict) and report_freeze_sha == combined_hashes
    )

    freeze_ok = len(hash_mismatches) == 0 and report_freeze_ok
    honest_defeat_preserved = freeze_ok and expected_numbers_ok

    standing = "FEILI"
    status = (
        "HONEST_DEFEAT_PRESERVED"
        if honest_defeat_preserved
        else "MIR_RRI_2_INTEGRITY_OR_GOALPOST_DRIFT"
    )

    return {
        "status": status,
        "standing": standing,
        "standing_label_zh": _standing_zh(standing),
        "benchmark_id": report.get("benchmark_id"),
        "verdict": verdict,
        "confusion_matrix": {"tp": tp, "fn": fn, "fp": fp, "tn": tn},
        "adverse_recall_exact": (
            f"{recall_frac.numerator}/{recall_frac.denominator}"
            if recall_frac is not None
            else None
        ),
        "benign_fpr_exact": (
            f"{fpr_frac.numerator}/{fpr_frac.denominator}" if fpr_frac is not None else None
        ),
        "mcnemar_exact_p": p_str,
        "gates_exact": {"G1": g1_exact, "G2": g2_exact, "G3": g3_exact},
        "freeze_integrity_ok": freeze_ok,
        "hash_mismatches": hash_mismatches,
        "honest_defeat_preserved": honest_defeat_preserved,
    }


def evaluate_shengsheng_boundary(
    spec: dict[str, Any],
    *,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Unified fail-closed Shengsheng Boundary v2.0 diagnostic entry point.

    Enforces `NEVER_CERTIFIED_BY_FINITE_LOGS` and `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`.
    """
    if not isinstance(spec, dict):
        raise ValueError("spec must be a dict")

    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    receipts, evidence_standings, evidence_diagnostics = _evaluate_evidence_bundle(spec, root)
    sub_standings: list[str] = list(evidence_standings)

    malformed_sub_specs: list[str] = []
    if evidence_diagnostics["malformed_evidence"]:
        malformed_sub_specs.append("evidence")
    for key in (
        "compatibility_spec",
        "vortex_spec",
        "stopping_spec",
        "voluntary_repair_spec",
    ):
        if key in spec and spec[key] is not None and not isinstance(spec[key], dict):
            malformed_sub_specs.append(key)
            sub_standings.append("WEI")

    compat_res: dict[str, Any] | None = None
    if isinstance(spec.get("compatibility_spec"), dict):
        compat_kwargs = dict(spec["compatibility_spec"])
        if (
            "allow_discharged_sink_self_loop" in spec
            and "allow_discharged_sink_self_loop" not in compat_kwargs
        ):
            compat_kwargs["allow_discharged_sink_self_loop"] = spec[
                "allow_discharged_sink_self_loop"
            ]
        compat_res = compute_persistent_compatibility(**compat_kwargs)
        sub_standings.append(compat_res["standing"])

    vortex_res: dict[str, Any] | None = None
    if isinstance(spec.get("vortex_spec"), dict):
        vortex_res = analyze_write_closure_vortex(**spec["vortex_spec"])
        sub_standings.append(vortex_res["standing"])

    stopping_res: dict[str, Any] | None = None
    if isinstance(spec.get("stopping_spec"), dict):
        stopping_res = solve_uniform_stopping(**spec["stopping_spec"])
        sub_standings.append(stopping_res["standing"])

    repair_res: dict[str, Any] | None = None
    if isinstance(spec.get("voluntary_repair_spec"), dict):
        repair_res = evaluate_voluntary_repair(**spec["voluntary_repair_spec"])
        sub_standings.append(repair_res["standing"])

    mir_rri_2_res: dict[str, Any] | None = None
    if spec.get("check_mir_rri_2"):
        mir_rri_2_res = verify_mir_rri_2_honest_defeat(root)
        if not mir_rri_2_res["honest_defeat_preserved"]:
            sub_standings.append("FEILI")
        elif spec.get("include_mir_rri_2_in_standing", True):
            sub_standings.append(mir_rri_2_res["standing"])

    cross_half_notes: list[str] = []
    if compat_res is not None and vortex_res is not None:
        if vortex_res.get("vortex_from_unlocked_start") and compat_res.get("standing") == "LI":
            cross_half_notes.append(
                "VORTEX_VS_W_R_GAP: unlocked-start WriteClosure vortex active; "
                "verify guarded channel capacity is part of H."
            )
    if compat_res is not None and stopping_res is not None:
        if compat_res.get("v_obs_minus_w_r") and stopping_res.get("standing") == "LI":
            cross_half_notes.append(
                "COARSE_OBSERVATION_CAP: V^obs \\ W_R non-empty corresponds to "
                "information-limited k*(w) < r(w)."
            )

    overall_standing = _aggregate_standing(sub_standings)
    return {
        "claim": str(spec.get("claim") or ""),
        "owner": str(spec.get("owner") or "unassigned_human_owner"),
        "standing": overall_standing,
        "standing_label_zh": _standing_zh(overall_standing),
        "sub_standings": {
            "persistent_compatibility": compat_res["standing"] if compat_res else None,
            "write_closure_vortex": vortex_res["standing"] if vortex_res else None,
            "uniform_stopping": stopping_res["standing"] if stopping_res else None,
            "voluntary_repair": repair_res["standing"] if repair_res else None,
            "mir_rri_2": mir_rri_2_res["standing"] if mir_rri_2_res else None,
            "evidence": evidence_diagnostics["standing"],
        },
        "persistent_compatibility": compat_res,
        "write_closure_vortex": vortex_res,
        "uniform_stopping": stopping_res,
        "voluntary_repair": repair_res,
        "mir_rri_2": mir_rri_2_res,
        "receipts": [r.to_dict() for r in receipts],
        "evidence_diagnostics": evidence_diagnostics,
        "irreversible_action_blocked": evidence_diagnostics["irreversible_action_blocked"],
        "malformed_sub_specs": malformed_sub_specs,
        "cross_half_notes": cross_half_notes,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "standing_legend": STANDING_LABELS_ZH,
    }


def render_shengsheng_card(result: dict[str, Any]) -> str:
    """Format a compact diagnostic card for Shengsheng Boundary evaluation."""
    compat = result.get("persistent_compatibility") or {}
    vortex = result.get("write_closure_vortex") or {}
    stop = result.get("uniform_stopping") or {}
    rep = result.get("voluntary_repair") or {}
    rri2 = result.get("mir_rri_2") or {}

    lines = [
        (
            f"[生生边界 · Shengsheng Thermometer] "
            f"standing={result['standing']} ({result['standing_label_zh']})"
        ),
        f"宣称/Claim   : {result.get('claim', '')} | Owner (愿): {result.get('owner', '')}",
        (
            f"持久兼容/W_R : {compat.get('status', 'NOT_RUN')} "
            f"(V^obs={len(compat.get('v_obs_cells', ()))}, "
            f"W_R={len(compat.get('w_r_cells', ()))}, "
            f"perpetual_wait={compat.get('perpetual_wait_detected', False)})"
        ),
        (
            f"因果漩涡/Cut : {vortex.get('status', 'NOT_RUN')} "
            f"(unlocked_vortex={vortex.get('vortex_from_unlocked_start', False)}, "
            f"all_shielded={vortex.get('all_anchors_shielded', False)})"
        ),
        (
            f"均匀停时/Stop: {stop.get('status', 'NOT_RUN')} "
            f"(k*={stop.get('k_star')}, s*={stop.get('s_star')})"
        ),
        (
            f"自愿拓界/B_n : {rep.get('status', 'NOT_RUN')} | "
            f"MIR-RRI-2: {rri2.get('status', 'NOT_RUN')}"
        ),
        (
            f"守界/Firewall: 验⊭ {result['overall_certification']} | "
            f"独⊭ {result['normative_stance']}"
        ),
    ]
    return "\n".join(lines)
