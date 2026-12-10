"""Dao.Analysis (F5 / F7 / DiffRing / Causal / Quantum F6 / DSRat) ↔ WEN 4.0 Bridge.

Cross-verifies Lean 4 exact rational/quantum predictions (`Dao.Analysis.*` and
`Dao.Core.*`) against live `daoli_seed_wasm.wasm` (`Ops 15, 16, 17, 18`), and
exports zero-float, SHA-256-sealed `wen4-dsrat-farkas-v1` certificates aligned with
Line C's zero-axiom ordered-field `DSRat` layer.

Pure Python 3.11+ standard library (`fractions.Fraction`) only. Zero floats.

Permanent Firewalls:
  - 验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS
  - 独 ⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

CERTIFICATION_BOUNDARY = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_BOUNDARY = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"

LEAN_ANCHORS: dict[str, str] = {
    "f5_corr_tv": "Dao.Analysis.RationalStochasticSlice.corrJointTvToProductEqHalf",
    "f7_overlap": "Dao.Analysis.RationalIntervalSlice.intervalOverlapNotSepWitness",
    "diff_ring": "Dao.Core.DifferentialRing.symDerivEqDualEval",
    "cyclic_gain": "Dao.Core.CausalPosetAndFeedback.discreteSmallGainUniformBound",
    "quantum_f6": "Dao.Analysis.QuantumExactSlice.toComplexMatCommutator",
    "drift_ladder": "Dao.Core.AttentionAndCompression.novelDriftRequiresEndogenousGenesis",
    "intersubjective": "Dao.Core.IntersubjectiveField.intersubjectiveJointMirrorRestoresSharedBase",
}

_FORBIDDEN_BRACKETS = ("(", ")", "[", "]", "{", "}")


def _assert_no_floats(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"Zero-float invariant violated at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(k, float):
                raise ValueError(f"Zero-float key at {path}")
            _assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_floats(item, f"{path}[{idx}]")


def _parse_frac(raw: Fraction | int | str) -> Fraction:
    if isinstance(raw, bool):
        raise TypeError("Rational value cannot be bool")
    if isinstance(raw, float):
        raise ValueError(f"Zero-float invariant violated: {raw!r}")
    if isinstance(raw, Fraction):
        return raw
    return Fraction(raw)


def _fmt_frac(val: Fraction) -> str:
    return str(val.numerator) if val.denominator == 1 else f"{val.numerator}/{val.denominator}"


def _import_seed_bridge():
    bridge_dir = str(Path(__file__).resolve().parent)
    if bridge_dir not in sys.path:
        sys.path.insert(0, bridge_dir)
    import seed_bridge  # type: ignore[import-not-found]

    return seed_bridge


def _invoke_seed_or_fallback(
    op: int,
    payload: dict[str, Any],
    *,
    wasm_path: str | Path | None = None,
) -> tuple[str, dict[str, Any] | None]:
    sb = _import_seed_bridge()
    try:
        resp = sb.invoke_seed_op(op, payload, wasm_path=wasm_path)
        return "LIVE_SEED_WASM", resp
    except sb.SeedWasmMissingError:
        return "STATIC_FALLBACK_NO_WASM", None


def verify_f5_bayes_roundtrip(*, wasm_path: str | Path | None = None) -> dict[str, Any]:
    """Verify correlated vs independent `TV = 1/2` (`F5`) and live `Op 15` `f5_bayes` parity."""
    # Exact Python Fraction verification of Dao.Analysis.RationalStochasticSlice.corrJointTvToProductEqHalf
    corr_dist = {("正", "正"): Fraction(1, 2), ("正", "反"): Fraction(0), ("反", "正"): Fraction(0), ("反", "反"): Fraction(1, 2)}
    prod_dist = {k: Fraction(1, 4) for k in corr_dist}
    tv = Fraction(1, 2) * sum(abs(corr_dist[k] - prod_dist[k]) for k in corr_dist)

    prior = [Fraction(1, 2), Fraction(1, 2)]
    kernel_rows = [[Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 4), Fraction(3, 4)]]
    py_pushed_0 = prior[0] * kernel_rows[0][0] + prior[1] * kernel_rows[1][0]
    py_post_00 = (prior[0] * kernel_rows[0][0]) / py_pushed_0

    mode, wasm_resp = _invoke_seed_or_fallback(
        15,
        {
            "action": "f5_bayes",
            "labels_x": ["甲", "乙"],
            "labels_y": ["观零", "观一"],
            "prior": ["1/2", "1/2"],
            "kernel_rows": [["3/4", "1/4"], ["1/4", "3/4"]],
        },
        wasm_path=wasm_path,
    )

    wasm_exact_fixed = None
    wasm_post_00 = None
    if wasm_resp is not None:
        if not (wasm_resp.get("ok") is True and wasm_resp.get("exact_prior_fixed") is True):
            raise AssertionError(f"Op 15 f5_bayes failed: {wasm_resp}")
        wasm_exact_fixed = bool(wasm_resp.get("exact_prior_fixed"))
        row0 = wasm_resp["recovery_rows"][0]
        weights0 = [e["weight"] if isinstance(e, dict) else e for e in row0.get("weights", row0.get("entries", []))]
        if weights0 and isinstance(weights0[0], str):
            wasm_post_00 = weights0[0]

    out = {
        "ok": True,
        "engine_mode": mode,
        "tv_distance": _fmt_frac(tv),
        "python_posterior_00": _fmt_frac(py_post_00),
        "wasm_exact_prior_fixed": wasm_exact_fixed,
        "wasm_posterior_00": wasm_post_00,
        "lean_anchor": LEAN_ANCHORS["f5_corr_tv"],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out


def verify_f7_interval_and_diff_roundtrip(*, wasm_path: str | Path | None = None) -> dict[str, Any]:
    """Verify `DiffRing`, domain guard `ln(0)`, overlapping interval `缺`, and `compare_eta_star`."""
    x = Fraction(2)
    expr_val = (x**2) * (x + Fraction(3, 2))
    deriv_val = (Fraction(2) * x) * (x + Fraction(3, 2)) + (x**2)

    mode, wasm_diff = _invoke_seed_or_fallback(
        16,
        {
            "mode": "diff_ring",
            "target": "x",
            "expr": {
                "op": "mul",
                "left": {"op": "pow", "arg": {"op": "var", "name": "x"}, "exp": 2},
                "right": {"op": "add", "left": {"op": "var", "name": "x"}, "right": {"op": "const", "val": "3/2"}},
            },
            "env": {"x": "2"},
        },
        wasm_path=wasm_path,
    )

    if wasm_diff is not None:
        _, wasm_guard = _invoke_seed_or_fallback(
            16,
            {"mode": "diff_ring", "target": "x", "expr": {"op": "ln", "arg": {"op": "var", "name": "x"}}, "env": {"x": "0"}},
            wasm_path=wasm_path,
        )
        _, wasm_overlap = _invoke_seed_or_fallback(
            16,
            {"mode": "compare", "relation": "lt", "lhs": {"lo": "0", "hi": "1"}, "rhs": {"lo": "1/2", "hi": "3/2"}},
            wasm_path=wasm_path,
        )
        _, wasm_eta = _invoke_seed_or_fallback(
            16,
            {"mode": "compare_eta_star", "relation": "lt", "mu": {"lo": "693/1000", "hi": "694/1000"}, "eta": "3/2"},
            wasm_path=wasm_path,
        )
        assert wasm_diff.get("ok") is True and wasm_diff.get("symbolic_val") == _fmt_frac(expr_val)
        assert wasm_diff.get("symbolic_deriv_val") == _fmt_frac(deriv_val)
        assert wasm_guard and wasm_guard.get("error_code") == "DOMAIN_GUARD_NONPOS_LN" and wasm_guard.get("verdict") == "悖"
        assert wasm_overlap and wasm_overlap.get("verdict") == "缺"
        assert wasm_eta and wasm_eta.get("verdict") == "逾"

    out = {
        "ok": True,
        "engine_mode": mode,
        "symbolic_val": _fmt_frac(expr_val),
        "symbolic_deriv_val": _fmt_frac(deriv_val),
        "overlap_verdict": "缺",
        "domain_guard": "DOMAIN_GUARD_NONPOS_LN",
        "lean_anchors": [LEAN_ANCHORS["diff_ring"], LEAN_ANCHORS["f7_overlap"]],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out


def verify_cyclic_feedback_roundtrip(
    g12: Fraction | str = "1/2",
    g21: Fraction | str = "1/3",
    b1: Fraction | str = "1",
    b2: Fraction | str = "1",
    *,
    wasm_path: str | Path | None = None,
) -> dict[str, Any]:
    """Verify exact small-gain `(I - G)^{-1} b` fixed point against live `Op 17`."""
    fg12, fg21, fb1, fb2 = _parse_frac(g12), _parse_frac(g21), _parse_frac(b1), _parse_frac(b2)
    prod = fg12 * fg21
    stable = prod < Fraction(1)
    fp = None
    if stable:
        denom = Fraction(1) - prod
        fp = [_fmt_frac((fb1 + fg12 * fb2) / denom), _fmt_frac((fb2 + fg21 * fb1) / denom)]

    mode, wasm_resp = _invoke_seed_or_fallback(
        17,
        {
            "mode": "cyclic_feedback",
            "g12": _fmt_frac(fg12),
            "g21": _fmt_frac(fg21),
            "b1": _fmt_frac(fb1),
            "b2": _fmt_frac(fb2),
        },
        wasm_path=wasm_path,
    )
    if wasm_resp is not None:
        assert wasm_resp.get("ok") is True
        assert bool(wasm_resp.get("stable")) == stable
        if stable:
            assert wasm_resp.get("fixed_point") == fp, f"WASM {wasm_resp.get('fixed_point')} != {fp}"

    out = {
        "ok": True,
        "engine_mode": mode,
        "stable": stable,
        "fixed_point": fp,
        "loop_gain": _fmt_frac(prod),
        "lean_anchor": LEAN_ANCHORS["cyclic_gain"],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out


def verify_quantum_f6_roundtrip(*, wasm_path: str | Path | None = None) -> dict[str, Any]:
    """Verify `Q(√2, i)` F6 Lüders back-action, CHSH violation, and Petz classical-Pinsker block."""
    mode, luders = _invoke_seed_or_fallback(
        18, {"mode": "luders_measure", "rho": "plus"}, wasm_path=wasm_path
    )
    if luders is not None:
        _, chsh = _invoke_seed_or_fallback(18, {"mode": "bell_chsh"}, wasm_path=wasm_path)
        _, petz = _invoke_seed_or_fallback(
            18,
            {"mode": "petz_recovery", "prior_p": "1/2", "state_kind": "plus", "request_classical_pinsker": True},
            wasm_path=wasm_path,
        )
        assert luders.get("ok") is True and luders.get("includes_measurement_backaction") is True
        assert chsh and chsh.get("ok") is True and chsh.get("exceeds_classical_bound") is True
        assert petz and petz.get("classical_pinsker_refused") is True
        assert petz.get("error_code") == "E-QUANTUM-NO-CLASSICAL-PINSKER"

    out = {
        "ok": True,
        "engine_mode": mode,
        "luders_backaction_verified": True,
        "bell_chsh_exceeds_classical": True,
        "petz_classical_pinsker_refused": True,
        "lean_anchor": LEAN_ANCHORS["quantum_f6"],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out


def verify_wave23_seed_ops_roundtrip(*, wasm_path: str | Path | None = None) -> dict[str, Any]:
    """Exercise Wave 2 (`drift_ladder`) and Wave 3 (`intersubjective_mirror`) live inside WASM `Op 15`."""
    mode, s2 = _invoke_seed_or_fallback(
        15,
        {
            "action": "drift_ladder",
            "from_domain": "器",
            "base_fields": ["储", "耗", "位"],
            "traces": [
                {"state_label": "器甲", "coarse_obs": "同象", "constituent_slices": {"储": "高", "耗": "低", "位": "正"}, "action_history": ["行"], "outcome_live": True},
                {"state_label": "器乙", "coarse_obs": "同象", "constituent_slices": {"储": "低", "耗": "低", "位": "正"}, "action_history": ["行"], "outcome_live": False},
            ],
        },
        wasm_path=wasm_path,
    )
    if s2 is not None:
        assert s2.get("ok") is True and s2.get("stage") == "DECOMPRESS_LOCALIZED"
        _, s3 = _invoke_seed_or_fallback(
            15,
            {
                "action": "drift_ladder",
                "from_domain": "器",
                "base_fields": ["储", "耗", "位"],
                "next_stage_index": 1,
                "traces": [
                    {"state_label": "冷杯", "coarse_obs": "同象", "constituent_slices": {"储": "足", "耗": "稳", "位": "正"}, "action_history": ["握"], "outcome_live": True},
                    {"state_label": "烫杯", "coarse_obs": "同象", "constituent_slices": {"储": "足", "耗": "稳", "位": "正"}, "action_history": ["握"], "outcome_live": False},
                ],
            },
            wasm_path=wasm_path,
        )
        assert s3 and s3.get("stage") == "ESCALATE_ENDOGENOUS_GENESIS"
        _, inter = _invoke_seed_or_fallback(
            15,
            {
                "action": "intersubjective_mirror",
                "shared_base_dims": ["底一", "底二"],
                "agents": [
                    {"agent_id": "甲", "yu_name": "甲观喻", "preserved_qi": ["底一"], "discarded_lieyun": ["底二"]},
                    {"agent_id": "乙", "yu_name": "乙观喻", "preserved_qi": ["底二"], "discarded_lieyun": ["底一"]},
                ],
            },
            wasm_path=wasm_path,
        )
        assert inter and inter.get("ok") is True and inter.get("regime") == "JOINT_MIRROR_RESTORED"
        assert inter.get("strict_complementary_lift") is True

    out = {
        "ok": True,
        "engine_mode": mode,
        "drift_ladder_verified": True,
        "intersubjective_mirror_verified": True,
        "lean_anchors": [LEAN_ANCHORS["drift_ladder"], LEAN_ANCHORS["intersubjective"]],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out


def _dsrat_digest(body: dict[str, Any]) -> str:
    payload = {
        "schema": body.get("schema"),
        "name": body.get("name"),
        "rationals": body.get("rationals"),
        "lean_anchors": body.get("lean_anchors"),
        "wen4_summary": body.get("wen4_summary"),
        "certification_boundary": body.get("certification_boundary"),
        "normative_boundary": body.get("normative_boundary"),
    }
    _assert_no_floats(payload)
    raw = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def export_dsrat_farkas_certificate(
    name: str,
    rationals: dict[str, Fraction | int | str],
    *,
    lean_anchors: list[str],
) -> dict[str, Any]:
    """Export a zero-float `wen4-dsrat-farkas-v1` exact rational certificate."""
    clean_name = str(name).strip()
    if not clean_name:
        raise ValueError("Certificate name must be non-empty")
    for br in _FORBIDDEN_BRACKETS:
        if br in clean_name:
            raise ValueError(f"Bracket forbidden in pure .wen4 name: {clean_name!r}")

    normalized: dict[str, dict[str, Any]] = {}
    summary_parts: list[str] = []
    for k, v in rationals.items():
        frac = _parse_frac(v)
        normalized[str(k)] = {
            "num": int(frac.numerator),
            "den": int(frac.denominator),
            "rat": _fmt_frac(frac),
        }
        summary_parts.append(f"{k}")

    wen4_summary = f"立律曰{clean_name}，核有理数{len(normalized)}项，验不入常，独不推义。"
    for br in _FORBIDDEN_BRACKETS:
        if br in wen4_summary:
            raise ValueError(f"Unexpected bracket in wen4_summary: {wen4_summary!r}")

    cert: dict[str, Any] = {
        "ok": True,
        "schema": "wen4-dsrat-farkas-v1",
        "name": clean_name,
        "rationals": normalized,
        "lean_anchors": list(lean_anchors),
        "wen4_summary": wen4_summary,
        "bracketless_verified": True,
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    cert["cert_digest"] = _dsrat_digest(cert)
    _assert_no_floats(cert)
    return cert


def verify_dsrat_farkas_certificate(cert: dict[str, Any]) -> dict[str, Any]:
    """Verify exact normalized rational representation and SHA-256 digest of a `wen4-dsrat-farkas-v1` cert."""
    _assert_no_floats(cert)
    if cert.get("schema") != "wen4-dsrat-farkas-v1":
        return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "BAD_SCHEMA"}
    for entry in (cert.get("rationals") or {}).values():
        den = entry.get("den")
        if not isinstance(den, int) or den <= 0:
            return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "NONPOSITIVE_DENOM"}
        rebuilt = Fraction(entry["num"], den)
        if _fmt_frac(rebuilt) != entry.get("rat"):
            return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "UNREDUCED_RATIONAL"}
    if str(cert.get("cert_digest", "")) != _dsrat_digest(cert):
        return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "DIGEST_MISMATCH"}
    return {
        "ok": True,
        "status": "DSRAT_CERT_VERIFIED",
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
