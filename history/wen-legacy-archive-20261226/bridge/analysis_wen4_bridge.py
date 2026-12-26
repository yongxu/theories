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
    "f5_corr_tv": "Dao.Analysis.Probability.RationalStochastic.corrJointTvToProductEqHalf",
    "f7_overlap": "Dao.Analysis.Probability.RationalInterval.intervalOverlapNotSepWitness",
    "diff_ring": "Dao.Core.WenSemantics.DifferentialRing.symDerivEqDualEval",
    "cyclic_gain": "Dao.Core.Structure.CausalPoset.discreteSmallGainUniformBound",
    "quantum_f6": "Dao.Analysis.Geometry.QuantumExactSlice.toComplexMatCommutator",
    "drift_ladder": "Dao.Core.Extensions.AttentionAndCompression.novelSplitOpenedByProbe",
    "intersubjective": "Dao.Core.Extensions.IntersubjectiveField.joinedListSeparatesBothMerges",
}

_FORBIDDEN_BRACKETS = ("(", ")", "[", "]", "{", "}")

ENGINE_LIVE = "LIVE_SEED_WASM"
ENGINE_FALLBACK = "STATIC_FALLBACK_NO_WASM"


class Wen4BridgeCheckError(AssertionError):
    """A live WASM cross-check disagreed with the exact Python / Lean-side prediction.

    Subclasses `AssertionError` for backward compatibility, but is always raised
    explicitly, so `python3 -O` (which strips `assert`) cannot skip the check.
    """


def _require(cond: object, msg: str) -> None:
    if not cond:
        raise Wen4BridgeCheckError(msg)


def _live_verified(mode: str, checks_executed: int) -> bool:
    """A `*_verified` flag is true only if the live engine ran and its checks executed."""
    return mode == ENGINE_LIVE and checks_executed > 0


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
        return ENGINE_LIVE, resp
    except sb.SeedWasmMissingError:
        return ENGINE_FALLBACK, None


def verify_f5_bayes_roundtrip(*, wasm_path: str | Path | None = None) -> dict[str, Any]:
    """Verify correlated vs independent `TV = 1/2` (`F5`) and live `Op 15` `f5_bayes` parity."""
    # Exact Python Fraction verification of Dao.Analysis.Probability.RationalStochastic.corrJointTvToProductEqHalf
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
    checks = 0
    if wasm_resp is not None:
        _require(
            wasm_resp.get("ok") is True and wasm_resp.get("exact_prior_fixed") is True,
            f"Op 15 f5_bayes failed: {wasm_resp}",
        )
        checks += 1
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
        "live_checks_executed": checks,
        "live_verified": _live_verified(mode, checks),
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

    checks = 0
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
        _require(
            wasm_diff.get("ok") is True and wasm_diff.get("symbolic_val") == _fmt_frac(expr_val),
            f"Op 16 diff_ring value mismatch: {wasm_diff}",
        )
        _require(
            wasm_diff.get("symbolic_deriv_val") == _fmt_frac(deriv_val),
            f"Op 16 diff_ring derivative mismatch: {wasm_diff}",
        )
        _require(
            wasm_guard
            and wasm_guard.get("error_code") == "DOMAIN_GUARD_NONPOS_LN"
            and wasm_guard.get("verdict") == "悖",
            f"Op 16 ln domain guard mismatch: {wasm_guard}",
        )
        _require(
            wasm_overlap and wasm_overlap.get("verdict") == "缺",
            f"Op 16 overlapping-interval verdict mismatch: {wasm_overlap}",
        )
        _require(
            wasm_eta and wasm_eta.get("verdict") == "逾",
            f"Op 16 compare_eta_star verdict mismatch: {wasm_eta}",
        )
        checks += 5

    out = {
        "ok": True,
        "engine_mode": mode,
        "symbolic_val": _fmt_frac(expr_val),
        "symbolic_deriv_val": _fmt_frac(deriv_val),
        "overlap_verdict": "缺",
        "domain_guard": "DOMAIN_GUARD_NONPOS_LN",
        "live_checks_executed": checks,
        "live_verified": _live_verified(mode, checks),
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
    checks = 0
    if wasm_resp is not None:
        _require(wasm_resp.get("ok") is True, f"Op 17 cyclic_feedback failed: {wasm_resp}")
        _require(
            bool(wasm_resp.get("stable")) == stable,
            f"Op 17 stability mismatch: WASM {wasm_resp.get('stable')} != {stable}",
        )
        checks += 2
        if stable:
            _require(
                wasm_resp.get("fixed_point") == fp,
                f"WASM {wasm_resp.get('fixed_point')} != {fp}",
            )
            checks += 1

    out = {
        "ok": True,
        "engine_mode": mode,
        "stable": stable,
        "fixed_point": fp,
        "loop_gain": _fmt_frac(prod),
        "live_checks_executed": checks,
        "live_verified": _live_verified(mode, checks),
        "lean_anchor": LEAN_ANCHORS["cyclic_gain"],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out


def verify_quantum_f6_roundtrip(*, wasm_path: str | Path | None = None) -> dict[str, Any]:
    """Verify `Q(√2, i)` F6 Lüders back-action, CHSH violation, and Petz classical-Pinsker block."""
    mode, luders = _invoke_seed_or_fallback(
        18,
        {"mode": "luders_measure", "rho": "plus", "proj0": "P0", "proj1": "P1"},
        wasm_path=wasm_path,
    )
    checks = 0
    if luders is not None:
        _, chsh = _invoke_seed_or_fallback(18, {"mode": "bell_chsh"}, wasm_path=wasm_path)
        _, petz = _invoke_seed_or_fallback(
            18,
            {"mode": "petz_recovery", "prior_p": "1/2", "state_kind": "plus", "request_classical_pinsker": True},
            wasm_path=wasm_path,
        )
        _require(
            luders.get("ok") is True and luders.get("includes_measurement_backaction") is True,
            f"Op 18 luders_measure failed: {luders}",
        )
        _require(
            chsh and chsh.get("ok") is True and chsh.get("exceeds_classical_bound") is True,
            f"Op 18 bell_chsh failed: {chsh}",
        )
        _require(
            petz
            and petz.get("classical_pinsker_refused") is True
            and petz.get("error_code") == "E-QUANTUM-NO-CLASSICAL-PINSKER",
            f"Op 18 petz_recovery classical-Pinsker refusal failed: {petz}",
        )
        checks += 3

    live = _live_verified(mode, checks)
    out = {
        "ok": True,
        "engine_mode": mode,
        # These three are WASM-side observations; with no live engine they were not checked.
        "luders_backaction_verified": live,
        "bell_chsh_exceeds_classical": live,
        "petz_classical_pinsker_refused": live,
        "live_checks_executed": checks,
        "live_verified": live,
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
    drift_checks = 0
    inter_checks = 0
    if s2 is not None:
        _require(
            s2.get("ok") is True and s2.get("stage") == "DECOMPRESS_LOCALIZED",
            f"Op 15 drift_ladder stage 1 mismatch: {s2}",
        )
        drift_checks += 1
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
        _require(
            s3 and s3.get("stage") == "ESCALATE_ENDOGENOUS_GENESIS",
            f"Op 15 drift_ladder escalation mismatch: {s3}",
        )
        drift_checks += 1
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
        _require(
            inter
            and inter.get("ok") is True
            and inter.get("regime") == "JOINT_MIRROR_RESTORED"
            and inter.get("strict_complementary_lift") is True,
            f"Op 15 intersubjective_mirror mismatch: {inter}",
        )
        inter_checks += 1

    out = {
        "ok": True,
        "engine_mode": mode,
        # True only when the live WASM engine ran and every check above executed and held.
        "drift_ladder_verified": _live_verified(mode, drift_checks),
        "intersubjective_mirror_verified": _live_verified(mode, inter_checks),
        "live_checks_executed": drift_checks + inter_checks,
        "live_verified": _live_verified(mode, drift_checks) and _live_verified(mode, inter_checks),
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
    rationals = cert.get("rationals")
    if not isinstance(rationals, dict) or not rationals:
        return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "MISSING_RATIONALS"}
    for entry in rationals.values():
        if not isinstance(entry, dict):
            return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "MALFORMED_RATIONAL"}
        num = entry.get("num")
        den = entry.get("den")
        if isinstance(num, bool) or not isinstance(num, int):
            return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "NON_INTEGER_NUMERATOR"}
        if isinstance(den, bool) or not isinstance(den, int) or den <= 0:
            return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "NONPOSITIVE_DENOM"}
        rebuilt = Fraction(num, den)
        if rebuilt.numerator != num or rebuilt.denominator != den or _fmt_frac(rebuilt) != entry.get("rat"):
            return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "UNREDUCED_RATIONAL"}
    if str(cert.get("cert_digest", "")) != _dsrat_digest(cert):
        return {"ok": False, "status": "DSRAT_CERT_TAMPERED", "reason": "DIGEST_MISMATCH"}
    return {
        "ok": True,
        "status": "DSRAT_CERT_VERIFIED",
        # Honest scope: this checks that each entry is a reduced exact rational and that the
        # unkeyed SHA-256 digest matches. It does not re-check any Farkas inequality or
        # dual multiplier, nor that the named Lean anchors exist or entail these values;
        # an unkeyed digest detects edits, it does not authenticate who wrote the cert.
        "verification_scope": "REDUCED_RATIONALS_AND_DIGEST_ONLY",
        "farkas_inequalities_checked": False,
        "lean_anchors_checked": False,
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
