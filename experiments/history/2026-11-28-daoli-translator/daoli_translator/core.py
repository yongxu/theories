"""Core exact-rational structural spec checker for 道理 / wisdom cases (pure stdlib).

AI-written (28 November 2026). Evaluates human- or AI-authored 6-slot structural specifications
across domains (AI pipelines, ecosystems, organizations, classical wisdom readings) using exact
`int`/`Fraction` arithmetic, strict input validation, threat-model-scoped checks, mandatory Rule 2
falsifiers, and exact receipt-verified Lean declaration anchors.

Rule 2 boundary: This tool checks the finite rational model parameters written into the supplied
spec—it does NOT automatically extract models from prose, and NEVER certifies that a real system
or historical text obeys those premises in reality.
"""
from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence


def to_nonneg_frac(val: Any, field_name: str) -> Fraction:
    if isinstance(val, bool) or val is None:
        raise ValueError(f"Field {field_name!r} requires a non-negative rational number, got {val!r}")
    if isinstance(val, (int, Fraction)):
        f = Fraction(val)
    elif isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"Field {field_name!r} cannot be blank")
        f = Fraction(s)
    elif isinstance(val, float):
        f = Fraction(str(val))
    else:
        raise ValueError(f"Cannot convert field {field_name!r}={val!r} to exact Fraction")
    if f < 0:
        raise ValueError(f"Field {field_name!r} must be >= 0, got {f}")
    return f


def require_bool(mapping: Mapping[str, Any], key: str, default: bool | None = None) -> bool:
    if key not in mapping:
        if default is not None:
            return default
        raise ValueError(f"Missing required boolean field {key!r}")
    val = mapping[key]
    if not isinstance(val, bool):
        raise ValueError(f"Field {key!r} must be an actual JSON boolean (true/false), got {val!r}")
    return val


@dataclass(frozen=True)
class CheckOutcome:
    check_id: str
    status: str  # "OBSTRUCTED" | "BLIND_UNCONSTRAINED" | "GUARDED" | "NOT_APPLICABLE" | "ETHICAL_BOUNDARY_OPEN"
    summary: str
    evidence: dict[str, Any]
    constructive_exit: str
    lean_anchor: str


@dataclass(frozen=True)
class DiagnosisReport:
    case_id: str
    domain: str
    title: str
    source_language_statement: str
    parameter_provenance: str
    overall_structural_status: str  # "OBSTRUCTED" | "BLIND_UNCONSTRAINED" | "GUARDED"
    overall_certification: str  # always "NEVER_CERTIFIED_BY_STATIC_SPEC"
    checks: tuple[CheckOutcome, ...]
    constructive_exits: tuple[str, ...]
    overlap_with_lean: str
    divergence_from_lean: str
    rule2_falsifiers: tuple[str, ...]
    lean_anchors: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "case_id": self.case_id,
            "domain": self.domain,
            "title": self.title,
            "source_language_statement": self.source_language_statement,
            "parameter_provenance": self.parameter_provenance,
            "overall_structural_status": self.overall_structural_status,
            "overall_certification": self.overall_certification,
            "checks": [asdict(c) for c in self.checks],
            "constructive_exits": list(self.constructive_exits),
            "overlap_with_lean": self.overlap_with_lean,
            "divergence_from_lean": self.divergence_from_lean,
            "rule2_falsifiers": list(self.rule2_falsifiers),
            "lean_anchors": list(self.lean_anchors),
        }


def _require_nonempty_falsifiers(spec: Mapping[str, Any]) -> tuple[str, ...]:
    raw = spec.get("rule2_falsifiers")
    if not isinstance(raw, Sequence) or isinstance(raw, (str, bytes)) or len(raw) == 0:
        raise ValueError(f"Case {spec.get('case_id')!r} must state >= 1 explicit Rule 2 falsifier.")
    out: list[str] = []
    for item in raw:
        if not isinstance(item, str) or not item.strip():
            raise ValueError(f"Case {spec.get('case_id')!r} contains a non-string or blank Rule 2 falsifier: {item!r}")
        out.append(item.strip())
    return tuple(out)


def diagnose_case(spec: Mapping[str, Any]) -> DiagnosisReport:
    case_id = str(spec["case_id"])
    domain = str(spec["domain"])
    title = str(spec["title"])
    source_stmt = str(spec["source_language_statement"])
    provenance = str(spec.get("parameter_provenance", "authored_model_spec"))
    falsifiers = _require_nonempty_falsifiers(spec)
    lean_anchors = tuple(str(x) for x in spec.get("lean_anchors", ()))

    checks: list[CheckOutcome] = []
    exits: list[str] = []

    # 1. Coupling Blindness & Fiber Split
    coup = spec["couplings"]
    observed = set(coup["observed_channels"])
    sustaining = set(coup["sustaining_channels"])
    if not sustaining:
        raise ValueError(f"Case {case_id!r} must declare >= 1 sustaining channel.")
    unread_sustaining = sorted(sustaining - observed)
    has_room = require_bool(coup, "has_room_to_optimize_unread")
    if unread_sustaining and has_room:
        ex_msg = f"Widen selection interface to couple sustaining channels: {', '.join(unread_sustaining)}."
        exits.append(ex_msg)
        checks.append(
            CheckOutcome(
                check_id="coupling_blindness",
                status="OBSTRUCTED",
                summary=f"Uncoupled sustaining channels ({', '.join(unread_sustaining)}) with declared trade-off room.",
                evidence={"unread_sustaining": unread_sustaining, "has_room": has_room},
                constructive_exit=ex_msg,
                lean_anchor="Becoming.Optimum.least_of_room",
            )
        )
    elif unread_sustaining and not has_room:
        ex_msg = (
            f"Blind spot on ({', '.join(unread_sustaining)}) declared without trade-off room; "
            "verify empirically that hard constraints truly prevent draining them."
        )
        exits.append(ex_msg)
        checks.append(
            CheckOutcome(
                check_id="coupling_blindness",
                status="BLIND_UNCONSTRAINED",
                summary=(
                    f"Sustaining channels ({', '.join(unread_sustaining)}) are unread by the selector, "
                    "though trade-off room is declared false (blind spot exists; drain theorem premise not triggered)."
                ),
                evidence={"unread_sustaining": unread_sustaining, "has_room": has_room},
                constructive_exit=ex_msg,
                lean_anchor="Becoming.Flow.unselected_beyond_coupling",
            )
        )
    else:
        checks.append(
            CheckOutcome(
                check_id="coupling_blindness",
                status="GUARDED",
                summary="All declared sustaining channels appear in declared observed channels (subject to Rule 2).",
                evidence={"unread_sustaining": unread_sustaining, "has_room": has_room},
                constructive_exit="Keep monitoring for unmodeled fiber splits outside declared channels.",
                lean_anchor="Becoming.widening_heals_iff",
            )
        )

    # 2. Self-Referential Rule Capture (Meta-Attractor)
    cap = spec["capture_loop"]
    resets_fav = require_bool(cap, "rule_resets_from_favored_share")
    shaping_target = require_bool(cap, "shaping_becomes_target")
    ext_loss = require_bool(cap, "external_loss_enters_rule")
    captured = (resets_fav or shaping_target) and not ext_loss
    if captured:
        reasons: list[str] = []
        if resets_fav:
            reasons.append("rule resets from its favoured share")
        if shaping_target:
            reasons.append("rule-shaping becomes an optimization target")
        ex_msg = "Break closed self-refit: route independent external loss witnesses into rule updates."
        exits.append(ex_msg)
        checks.append(
            CheckOutcome(
                check_id="self_refit_capture",
                status="OBSTRUCTED",
                summary=f"Closed capture risk ({' and '.join(reasons)}) with no external loss channel entering rule updates.",
                evidence={
                    "rule_resets_from_favored_share": resets_fav,
                    "shaping_becomes_target": shaping_target,
                    "external_loss_enters_rule": ext_loss,
                },
                constructive_exit=ex_msg,
                lean_anchor="Becoming.ClosedCapture.lock_outlives_loss",
            )
        )
    else:
        checks.append(
            CheckOutcome(
                check_id="self_refit_capture",
                status="GUARDED",
                summary="External loss witness can enter rule updates (or neither self-refit condition is active).",
                evidence={
                    "rule_resets_from_favored_share": resets_fav,
                    "shaping_becomes_target": shaping_target,
                    "external_loss_enters_rule": ext_loss,
                },
                constructive_exit="Verify external loss channel remains unthinned over time.",
                lean_anchor="Becoming.ClosedCapture.turned_by_loss",
            )
        )

    # 3. Cadence vs. Reserve Headroom & Viability Cone (dimensionally consistent per-step upkeep)
    reserves = spec.get("sustaining_reserves")
    if not isinstance(reserves, Sequence) or len(reserves) == 0:
        raise ValueError(f"Case {case_id!r} must declare >= 1 sustaining reserve.")
    cad = spec["cadence"]
    lag = to_nonneg_frac(cad["review_lag_steps"], "cadence.review_lag_steps")
    switch_draw = to_nonneg_frac(cad["switchover_draw"], "cadence.switchover_draw")
    iface_draw = to_nonneg_frac(cad.get("interface_upkeep_draw", 0), "cadence.interface_upkeep_draw")
    breached_reserves: list[dict[str, str]] = []
    worst_cone_excess = Fraction(0)
    for r in reserves:
        rname = str(r["name"])
        r0 = to_nonneg_frac(r["initial"], f"reserve[{rname}].initial")
        floor = to_nonneg_frac(r["floor"], f"reserve[{rname}].floor")
        renew = to_nonneg_frac(r["renewal_per_step"], f"reserve[{rname}].renewal_per_step")
        draw = to_nonneg_frac(r["draw_per_step"], f"reserve[{rname}].draw_per_step")
        safe_draw = to_nonneg_frac(r["safe_draw_per_step"], f"reserve[{rname}].safe_draw_per_step")
        # Per-step net drain includes per-step interface upkeep consistently across lag steps
        net_drain = max(Fraction(0), draw + iface_draw - renew)
        needed = floor + net_drain * lag + switch_draw
        safe_sustainable = (safe_draw + iface_draw) <= renew
        if needed > r0 or not safe_sustainable:
            excess = max(Fraction(0), needed - r0)
            if excess > worst_cone_excess:
                worst_cone_excess = excess
            breached_reserves.append(
                {
                    "name": rname,
                    "initial": str(r0),
                    "needed_headroom": str(needed),
                    "safe_sustainable": str(safe_sustainable),
                }
            )
    if breached_reserves:
        ex_msg = (
            "Shorten review lag, raise pre-switch headroom, or lower interface upkeep so "
            "`floor + max(0, draw + iface_upkeep - renewal) * lag + switchover_draw <= initial` "
            "and `safe_draw + iface_upkeep <= renewal`."
        )
        exits.append(ex_msg)
        checks.append(
            CheckOutcome(
                check_id="cadence_and_viability_cone",
                status="OBSTRUCTED",
                summary=f"{len(breached_reserves)} sustaining reserve(s) breach cadence headroom or safe-step renewal.",
                evidence={"breached_reserves": breached_reserves, "max_shortfall": str(worst_cone_excess)},
                constructive_exit=ex_msg,
                lean_anchor="Becoming.PacedStock.slack_iff_of_drop_realized",
            )
        )
    else:
        checks.append(
            CheckOutcome(
                check_id="cadence_and_viability_cone",
                status="GUARDED",
                summary="Declared reserves satisfy cadence headroom and safe-step renewal inside the viability cone.",
                evidence={"reserves_checked": len(reserves), "lag": str(lag), "interface_upkeep": str(iface_draw)},
                constructive_exit="Keep post-switch reserve headroom monitored against burst shocks.",
                lean_anchor="Becoming.PacedStock.slack_certifies_fine_kernel",
            )
        )

    # 4. Concurrent Serialization, Complementary Witnesses & Anti-Gaming (threat-model gated)
    wit = spec["witnesses"]
    multi_actor = require_bool(wit, "concurrent_drawers", default=False)
    facade_risk = require_bool(wit, "strategic_or_split_facade_risk", default=True)
    live_reread = require_bool(wit, "live_post_commit_reread")
    xor_pair = require_bool(wit, "xor_complementary_pair")
    unannounced = require_bool(wit, "unannounced_challenge")

    missing_guards: list[str] = []
    if multi_actor and not live_reread:
        missing_guards.append("live_post_commit_reread")
    if facade_risk and not xor_pair:
        missing_guards.append("xor_complementary_pair")
    if facade_risk and not unannounced:
        missing_guards.append("unannounced_challenge")

    if not multi_actor and not facade_risk:
        checks.append(
            CheckOutcome(
                check_id="concurrent_and_witness_audit",
                status="NOT_APPLICABLE",
                summary="Neither concurrent drawers nor strategic/split-facade threat model is declared.",
                evidence={"concurrent_drawers": multi_actor, "strategic_or_split_facade_risk": facade_risk},
                constructive_exit="Re-enable witness checks if concurrency or strategic gaming enters.",
                lean_anchor="Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy",
            )
        )
    elif missing_guards:
        ex_msg = f"Add safeguards matching active threat model: {', '.join(missing_guards)}."
        exits.append(ex_msg)
        anchor = (
            "Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy"
            if "live_post_commit_reread" in missing_guards and not facade_risk
            else "Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse"
        )
        checks.append(
            CheckOutcome(
                check_id="concurrent_and_witness_audit",
                status="OBSTRUCTED",
                summary=f"Active concurrency/facade threat model lacks: {', '.join(missing_guards)}.",
                evidence={
                    "missing_guards": missing_guards,
                    "concurrent_drawers": multi_actor,
                    "strategic_or_split_facade_risk": facade_risk,
                },
                constructive_exit=ex_msg,
                lean_anchor=anchor,
            )
        )
    else:
        checks.append(
            CheckOutcome(
                check_id="concurrent_and_witness_audit",
                status="GUARDED",
                summary="Declared safeguards cover active concurrency and split-facade threat models.",
                evidence={
                    "missing_guards": [],
                    "concurrent_drawers": multi_actor,
                    "strategic_or_split_facade_risk": facade_risk,
                },
                constructive_exit="Maintain channel independence to prevent correlated witness drift.",
                lean_anchor="Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy",
            )
        )

    # 5. One-Way Dependents & `not_entails` Firewall (always distinguished from pure dynamics)
    deps = spec.get("one_way_dependents", [])
    uncounted_oneway: list[dict[str, Any]] = []
    for d in deps:
        affected = require_bool(d, "affected_by_choice")
        feeds_back = require_bool(d, "feeds_back_to_selector")
        counted = require_bool(d, "counted_in_rule")
        if affected and not feeds_back and not counted:
            entry: dict[str, Any] = {"name": str(d["name"])}
            if "threshold" in d and "projected_level" in d:
                thr = to_nonneg_frac(d["threshold"], f"dep[{d['name']}].threshold")
                proj = to_nonneg_frac(d["projected_level"], f"dep[{d['name']}].projected_level")
                entry["threshold"] = str(thr)
                entry["projected_level"] = str(proj)
                entry["breaches_threshold"] = proj < thr
            uncounted_oneway.append(entry)

    if uncounted_oneway:
        names = ", ".join(x["name"] for x in uncounted_oneway)
        checks.append(
            CheckOutcome(
                check_id="one_way_not_entails_boundary",
                status="ETHICAL_BOUNDARY_OPEN",
                summary=(
                    f"One-way dependent(s) ({names}) bear unreturned losses. "
                    "Dynamics-only laws never mention evaluative concern (`not_entails`); "
                    "counting them requires the explicit 生生 commitment."
                ),
                evidence={"uncounted_one_way_dependents": uncounted_oneway},
                constructive_exit="Explicitly decide whether to adopt the 生生 scope and add affected-party witness ports.",
                lean_anchor="Becoming.EvaluativeIndependence.Independent.cannot_entail_dep",
            )
        )
    else:
        checks.append(
            CheckOutcome(
                check_id="one_way_not_entails_boundary",
                status="GUARDED",
                summary=(
                    "Declared one-way dependents are explicitly registered in the rule "
                    "(an explicit 生生 choice, not forced by dynamics)."
                ),
                evidence={"uncounted_one_way_dependents": []},
                constructive_exit="Audit periodically for newly created silent downstream dependents.",
                lean_anchor="Becoming.ReadsOnlyDynamics.not_entails",
            )
        )

    if any(c.status == "OBSTRUCTED" for c in checks):
        overall_structural = "OBSTRUCTED"
    elif any(c.status == "BLIND_UNCONSTRAINED" for c in checks):
        overall_structural = "BLIND_UNCONSTRAINED"
    else:
        overall_structural = "GUARDED"

    return DiagnosisReport(
        case_id=case_id,
        domain=domain,
        title=title,
        source_language_statement=source_stmt,
        parameter_provenance=provenance,
        overall_structural_status=overall_structural,
        overall_certification="NEVER_CERTIFIED_BY_STATIC_SPEC",
        checks=tuple(checks),
        constructive_exits=tuple(exits),
        overlap_with_lean=str(spec["overlap_with_lean"]),
        divergence_from_lean=str(spec["divergence_from_lean"]),
        rule2_falsifiers=falsifiers,
        lean_anchors=lean_anchors,
    )


def collect_verified_receipt_declarations(repo_root: Path) -> set[str]:
    """Collect EXACT full-qualified Lean declarations strictly from passed verification receipts."""
    found: set[str] = set()
    lean_base = repo_root / "experiments/integrated-correction/general-framework/generative-basis/lean"

    # 1. Core Becoming receipt
    core_receipt = lean_base / "becoming/becoming-verification.json"
    if core_receipt.is_file():
        data = json.loads(core_receipt.read_text(encoding="utf-8"))
        if data.get("status", "passed") == "passed":
            for mod in data.get("modules", []):
                for d in mod.get("declarations", []):
                    name = d if isinstance(d, str) else str(d.get("name", ""))
                    if name:
                        found.add(name)

    # 2. All periphery verified receipts listed in periphery-manifest.json
    periph_manifest = lean_base / "periphery-manifest.json"
    if periph_manifest.is_file():
        pm = json.loads(periph_manifest.read_text(encoding="utf-8"))
        for entry in pm.get("modules", []):
            rp = lean_base / entry.get("receipt", "")
            if not rp.is_file():
                continue
            rj = json.loads(rp.read_text(encoding="utf-8"))
            if rj.get("status") != "passed":
                continue
            for m in rj.get("modules", []):
                for d in m.get("declarations", []):
                    name = d if isinstance(d, str) else str(d.get("name", ""))
                    if name:
                        found.add(name)

    # 3. Local SharedGrammarCoordination 0-axiom audit receipt (checked against live source sha256!)
    sgc_receipt = repo_root / "experiments/shared-grammar-coordination/lean-audit.json"
    sgc_src = repo_root / "experiments/shared-grammar-coordination/lean/Becoming/SharedGrammarCoordination.lean"
    if sgc_receipt.is_file() and sgc_src.is_file():
        sr = json.loads(sgc_receipt.read_text(encoding="utf-8"))
        live_sha = hashlib.sha256(sgc_src.read_bytes()).hexdigest()
        if sr.get("status") == "passed" and sr.get("with_axioms") == {} and sr.get("source_sha256") == live_sha:
            for d in sr.get("declarations", []):
                if isinstance(d, str) and d:
                    found.add(d)

    return found


def verify_lean_anchors(anchors: Sequence[str], repo_root: Path) -> tuple[list[str], list[str]]:
    """Verify EXACT full-qualified Lean declaration names strictly against passed receipts."""
    found = collect_verified_receipt_declarations(repo_root)
    ok: list[str] = []
    missing: list[str] = []
    for a in anchors:
        if a in found:
            ok.append(a)
        else:
            missing.append(a)
    return ok, missing
