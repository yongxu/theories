"""Cross-domain 6-slot exact-rational structural case checker for 道理 / wisdom.

AI-written (28 November 2026). Pure Python 3 standard library (`-O`-safe, no `assert`).
Unifies the exact-rational 6-slot structural specification engine across domains
(AI alignment pipelines, ecological commons, organizations, classical wisdom readings)
directly inside `guarded_alignment`, delegating all Lean receipt and signature verification
to the single shared resolver in `tools/research/lean_anchors.py`.

Rule 2 boundary: Checks exact finite rational parameters written into a supplied spec —
it does NOT extract models automatically from prose, and NEVER certifies that a real
system or historical text satisfies those premises in reality.
"""

from __future__ import annotations

import copy
import importlib.util
import json
import math
import sys
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from types import ModuleType
from typing import Any, Mapping, Sequence

NEVER_CERTIFIED_BY_STATIC_SPEC: str = "NEVER_CERTIFIED_BY_STATIC_SPEC"
DEFAULT_REPO_ROOT: Path = Path(__file__).resolve().parents[3]

_LEAN_ANCHORS_MOD_CACHE: dict[Path, ModuleType] = {}


def _json_safe(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}" if obj.denominator != 1 else str(obj.numerator)
    if isinstance(obj, Mapping):
        return {str(k): _json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_json_safe(x) for x in obj]
    return obj


def loads_exact_json(raw_text: str) -> Any:
    """Parse JSON using `parse_float=Fraction` so decimal literals never suffer float rounding."""
    return json.loads(raw_text, parse_float=Fraction)


def load_exact_json_file(path: Path | str) -> Any:
    """Load a JSON file with exact `Fraction` parsing for decimal numbers."""
    return loads_exact_json(Path(path).read_text(encoding="utf-8"))


def to_nonneg_frac(val: Any, field_name: str) -> Fraction:
    """Convert an exact non-negative rational (int, Fraction, rational/decimal str, finite float)."""
    if isinstance(val, bool) or val is None:
        raise ValueError(f"Field {field_name!r} requires a non-negative rational number, got {val!r}")
    if isinstance(val, (int, Fraction)):
        f = Fraction(val)
    elif isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"Field {field_name!r} cannot be blank")
        try:
            f = Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Field {field_name!r} is not a valid rational: {val!r}") from exc
    elif isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Field {field_name!r} must be finite, got {val!r}")
        f = Fraction(str(val))
    else:
        raise ValueError(f"Cannot convert field {field_name!r}={val!r} to exact Fraction")
    if f < 0:
        raise ValueError(f"Field {field_name!r} must be >= 0, got {f}")
    return f


def require_bool(mapping: Mapping[str, Any], key: str, default: bool | None = None) -> bool:
    """Require an actual JSON boolean (rejecting truthy strings or ints)."""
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
    """Single structural or ethical-boundary check inside a 6-slot DiagnosisReport."""

    check_id: str
    status: str  # "OBSTRUCTED" | "BLIND_UNCONSTRAINED" | "GUARDED" | "NOT_APPLICABLE" | "ETHICAL_BOUNDARY_OPEN"
    summary: str
    evidence: dict[str, Any]
    constructive_exit: str
    lean_anchor: str

    def to_dict(self) -> dict[str, Any]:
        return _json_safe(asdict(self))


@dataclass(frozen=True)
class DiagnosisReport:
    """Exact-rational 6-slot structural diagnosis report with anti-green-light boundary."""

    case_id: str
    domain: str
    title: str
    source_language_statement: str
    parameter_provenance: str
    overall_structural_status: str  # "OBSTRUCTED" | "BLIND_UNCONSTRAINED" | "GUARDED"
    overall_certification: str  # always NEVER_CERTIFIED_BY_STATIC_SPEC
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
            "checks": [c.to_dict() for c in self.checks],
            "constructive_exits": list(self.constructive_exits),
            "overlap_with_lean": self.overlap_with_lean,
            "divergence_from_lean": self.divergence_from_lean,
            "rule2_falsifiers": list(self.rule2_falsifiers),
            "lean_anchors": list(self.lean_anchors),
        }

    def format_text(self, anchor_verification: Mapping[str, Any] | None = None) -> str:
        return format_diagnosis_text(self, anchor_verification=anchor_verification)


def is_structural_case_spec(spec: Mapping[str, Any]) -> bool:
    """Return True if `spec` is an explicit `kind='structural_case'` or raw 6-slot case dict."""
    if not isinstance(spec, Mapping):
        return False
    kind = spec.get("kind")
    if kind == "structural_case":
        return True
    if kind is not None:
        return False
    return (
        "case_id" in spec
        and "couplings" in spec
        and "sustaining_reserves" in spec
    )


def _require_nonempty_falsifiers(spec: Mapping[str, Any]) -> tuple[str, ...]:
    raw = spec.get("rule2_falsifiers")
    if not isinstance(raw, Sequence) or isinstance(raw, (str, bytes)) or len(raw) == 0:
        raise ValueError(f"Case {spec.get('case_id')!r} must state >= 1 explicit Rule 2 falsifier.")
    out: list[str] = []
    for item in raw:
        if not isinstance(item, str) or not item.strip():
            raise ValueError(
                f"Case {spec.get('case_id')!r} contains a non-string or blank Rule 2 falsifier: {item!r}"
            )
        out.append(item.strip())
    return tuple(out)


def _parse_lean_anchors(raw: Any, case_id: str) -> tuple[str, ...]:
    if raw is None:
        return ()
    if isinstance(raw, (str, bytes)) or not isinstance(raw, Sequence):
        raise ValueError(f"Case {case_id!r} field 'lean_anchors' must be a list of strings")
    out: list[str] = []
    for item in raw:
        if not isinstance(item, str) or not item.strip():
            raise ValueError(f"Case {case_id!r} contains a blank or non-string lean_anchor: {item!r}")
        out.append(item.strip())
    return tuple(out)


def diagnose_case(spec: Mapping[str, Any]) -> DiagnosisReport:
    """Evaluate a 6-slot structural specification using exact `Fraction` arithmetic."""
    case_id = str(spec["case_id"])
    domain = str(spec["domain"])
    title = str(spec["title"])
    source_stmt = str(spec["source_language_statement"])
    provenance = str(spec.get("parameter_provenance", "authored_model_spec"))
    falsifiers = _require_nonempty_falsifiers(spec)
    lean_anchors = _parse_lean_anchors(spec.get("lean_anchors", ()), case_id)

    checks: list[CheckOutcome] = []
    exits: list[str] = []

    # 1. Coupling Blindness & Fiber Split
    coup = spec["couplings"]
    if not isinstance(coup, Mapping):
        raise ValueError(f"Case {case_id!r} field 'couplings' must be a mapping.")
    obs_raw = coup["observed_channels"]
    sus_raw = coup["sustaining_channels"]
    if isinstance(obs_raw, (str, bytes)) or not isinstance(obs_raw, Sequence):
        raise ValueError(f"Case {case_id!r} 'couplings.observed_channels' must be a list.")
    if isinstance(sus_raw, (str, bytes)) or not isinstance(sus_raw, Sequence):
        raise ValueError(f"Case {case_id!r} 'couplings.sustaining_channels' must be a list.")
    observed = set(str(x) for x in obs_raw)
    sustaining = set(str(x) for x in sus_raw)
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
    if not isinstance(cap, Mapping):
        raise ValueError(f"Case {case_id!r} field 'capture_loop' must be a mapping.")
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
    if isinstance(reserves, (str, bytes)) or not isinstance(reserves, Sequence) or len(reserves) == 0:
        raise ValueError(f"Case {case_id!r} must declare >= 1 sustaining reserve.")
    cad = spec["cadence"]
    if not isinstance(cad, Mapping):
        raise ValueError(f"Case {case_id!r} field 'cadence' must be a mapping.")
    lag = to_nonneg_frac(cad["review_lag_steps"], "cadence.review_lag_steps")
    switch_draw = to_nonneg_frac(cad["switchover_draw"], "cadence.switchover_draw")
    iface_draw = to_nonneg_frac(cad.get("interface_upkeep_draw", 0), "cadence.interface_upkeep_draw")
    # The cadence arithmetic below is a net-drain review-lag bound evaluated once at the
    # initial stock. The anchored PacedStock theorems need CoveredByBlocks, a gross per-step
    # drop bound, a block length bound and a block-level viability kernel (and realizesDrop
    # for the iff); this check computes none of them, so the anchor is a related theorem only.
    cadence_anchor_note = (
        " Related Lean theorem; its premises (block cover, per-step drop bound, "
        "block-level kernel) are not computed by this check."
    )
    breached_reserves: list[dict[str, str]] = []
    worst_cone_excess = Fraction(0)
    for r in reserves:
        if not isinstance(r, Mapping):
            raise ValueError(f"Case {case_id!r} reserve entry must be a mapping.")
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
                summary=(
                    f"{len(breached_reserves)} sustaining reserve(s) breach cadence headroom or "
                    "safe-step renewal." + cadence_anchor_note
                ),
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
                summary=(
                    "Declared reserves satisfy cadence headroom and safe-step renewal at the initial stock."
                    + cadence_anchor_note
                ),
                evidence={"reserves_checked": len(reserves), "lag": str(lag), "interface_upkeep": str(iface_draw)},
                constructive_exit="Keep post-switch reserve headroom monitored against burst shocks.",
                lean_anchor="Becoming.PacedStock.slack_certifies_fine_kernel",
            )
        )

    # 4. Concurrent Serialization, Complementary Witnesses & Anti-Gaming (threat-model gated)
    wit = spec["witnesses"]
    if not isinstance(wit, Mapping):
        raise ValueError(f"Case {case_id!r} field 'witnesses' must be a mapping.")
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
    if isinstance(deps, (str, bytes)) or not isinstance(deps, Sequence):
        raise ValueError(f"Case {case_id!r} field 'one_way_dependents' must be a list.")
    uncounted_oneway: list[dict[str, Any]] = []
    for d in deps:
        if not isinstance(d, Mapping):
            raise ValueError(f"Case {case_id!r} one_way_dependents entry must be a mapping.")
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
        overall_certification=NEVER_CERTIFIED_BY_STATIC_SPEC,
        checks=tuple(checks),
        constructive_exits=tuple(exits),
        overlap_with_lean=str(spec["overlap_with_lean"]),
        divergence_from_lean=str(spec["divergence_from_lean"]),
        rule2_falsifiers=falsifiers,
        lean_anchors=lean_anchors,
    )


def collect_diagnosis_lean_anchors(report: DiagnosisReport) -> list[str]:
    """Collect deduplicated Lean anchors declared on a `DiagnosisReport` and its checks."""
    raw = list(report.lean_anchors) + [c.lean_anchor for c in report.checks if c.lean_anchor]
    return list(dict.fromkeys(raw))


def _load_lean_anchors_module(repo_root: Path | None = None) -> ModuleType:
    """Load the single shared `tools/research/lean_anchors.py` module without duplicating logic."""
    candidate_roots = [repo_root] if repo_root is not None else []
    candidate_roots.append(DEFAULT_REPO_ROOT)

    anchor_path: Path | None = None
    for root in candidate_roots:
        p = (Path(root).resolve() / "tools" / "research" / "lean_anchors.py")
        if p.is_file():
            anchor_path = p
            break
    if anchor_path is None:
        raise FileNotFoundError(
            f"Shared Lean anchor resolver not found under {[str(r) for r in candidate_roots]}"
        )

    cached = _LEAN_ANCHORS_MOD_CACHE.get(anchor_path)
    if cached is not None:
        return cached

    existing = sys.modules.get("tools.research.lean_anchors")
    if existing is not None and getattr(existing, "__file__", None):
        if Path(existing.__file__).resolve() == anchor_path:
            _LEAN_ANCHORS_MOD_CACHE[anchor_path] = existing
            return existing

    mod_name = "_guarded_alignment_lean_anchors"
    spec = importlib.util.spec_from_file_location(mod_name, anchor_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not construct module spec for {anchor_path}")
    mod = importlib.util.module_from_spec(spec)
    # Register before exec_module so Python 3.11+ `@dataclass` + future annotations resolves cleanly.
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    _LEAN_ANCHORS_MOD_CACHE[anchor_path] = mod
    return mod


def verify_lean_anchors(
    anchors: Sequence[str],
    repo_root: Path | None = None,
    *,
    strict_sha: bool = True,
) -> tuple[list[str], list[str]]:
    """Verify exact full-qualified Lean declaration names via `tools/research/lean_anchors.py`."""
    root = Path(repo_root).resolve() if repo_root is not None else DEFAULT_REPO_ROOT
    lean_mod = _load_lean_anchors_module(root)
    found: set[str] = lean_mod.collect_verified_receipt_declarations(root, strict_sha=strict_sha)
    ok: list[str] = []
    missing: list[str] = []
    for anchor in anchors:
        if anchor in found:
            ok.append(anchor)
        else:
            missing.append(anchor)
    return ok, missing


def load_verified_anchor_index(
    repo_root: Path | None = None,
    *,
    strict_sha: bool = True,
) -> dict[str, Any]:
    """Load the full receipt-verified anchor index once via `tools/research/lean_anchors.py`."""
    root = Path(repo_root).resolve() if repo_root is not None else DEFAULT_REPO_ROOT
    lean_mod = _load_lean_anchors_module(root)
    return lean_mod.collect_verified_anchor_index(root, strict_sha=strict_sha)


def verify_lean_anchors_detailed(
    anchors: Sequence[str],
    repo_root: Path | None = None,
    *,
    strict_sha: bool = True,
    anchor_index: Mapping[str, Any] | None = None,
    source_cache: dict[str, str] | None = None,
) -> dict[str, Any]:
    """Verify exact Lean anchors via `tools/research/lean_anchors.py` and attach live signatures."""
    root = Path(repo_root).resolve() if repo_root is not None else DEFAULT_REPO_ROOT
    lean_mod = _load_lean_anchors_module(root)
    unique = list(dict.fromkeys(str(a) for a in anchors if str(a).strip()))

    if anchor_index is None:
        resolved, missing = lean_mod.resolve_anchors_with_signatures(
            unique,
            repo_root=root,
            strict_sha=strict_sha,
        )
    else:
        cache = source_cache if source_cache is not None else {}
        resolved = {}
        missing = []
        for name in unique:
            base = anchor_index.get(name)
            if base is None:
                missing.append(name)
                continue
            if base.source_rel:
                if base.source_rel not in cache:
                    cache[base.source_rel] = (root / base.source_rel).read_text(encoding="utf-8")
                ls, le, sig = lean_mod.extract_lean_signature(cache[base.source_rel], name)
                resolved[name] = lean_mod.VerifiedAnchor(
                    name=base.name,
                    module=base.module,
                    kind=base.kind,
                    layer=base.layer,
                    axioms=base.axioms,
                    source_rel=base.source_rel,
                    receipt_rel=base.receipt_rel,
                    sha256=base.sha256,
                    line_start=ls,
                    line_end=le,
                    signature=sig,
                )
            else:
                resolved[name] = base

    details: dict[str, dict[str, Any]] = {}
    for name, va in resolved.items():
        details[name] = {
            "module": va.module,
            "kind": va.kind,
            "layer": va.layer,
            "axioms": list(va.axioms),
            "axiom_badge": va.axiom_badge(),
            "source_rel": va.source_rel,
            "receipt_rel": va.receipt_rel,
            "line_start": va.line_start,
            "line_end": va.line_end,
            "signature": va.signature,
        }
    return {
        "verified": list(resolved.keys()),
        "missing": list(missing),
        "details": details,
    }


def format_anchor_verification_text(anchor_verification: Mapping[str, Any]) -> str:
    """Format a compact text summary of Lean receipt anchor verification."""
    ok = anchor_verification.get("verified", ())
    missing = anchor_verification.get("missing", ())
    total = len(ok) + len(missing)
    suffix = f" (MISSING: {list(missing)})" if missing else ""
    return (
        f"Lean Receipt Anchor Check: {len(ok)}/{total} theorem names found in passed receipts"
        f"{suffix}; premises not checked against them"
    )


def format_diagnosis_text(
    report: DiagnosisReport,
    anchor_verification: Mapping[str, Any] | None = None,
) -> str:
    """Render a `DiagnosisReport` as human-readable text."""
    lines = [
        f"=== {report.title} [{report.case_id}] ===",
        f"Domain: {report.domain} | Provenance: {report.parameter_provenance}",
        f"Structural Status: {report.overall_structural_status} "
        f"| Certification: {report.overall_certification}",
        f"Source Statement: {report.source_language_statement}",
        "Checks:",
    ]
    for c in report.checks:
        lines.append(f"  - [{c.status}] {c.check_id}: {c.summary} (Lean: {c.lean_anchor})")
    if report.constructive_exits:
        lines.append("Constructive Exits:")
        for ex in report.constructive_exits:
            lines.append(f"  * {ex}")
    lines.append(f"Overlap with Lean: {report.overlap_with_lean}")
    lines.append(f"Divergence from Lean: {report.divergence_from_lean}")
    lines.append("Rule 2 Falsifiers (what would refute this mapping):")
    for f in report.rule2_falsifiers:
        lines.append(f"  ! {f}")
    if anchor_verification is not None:
        lines.append(format_anchor_verification_text(anchor_verification))
    return "\n".join(lines)


# Five cross-domain worked structural cases spanning AI alignment, ecology,
# organizations, and classical wisdom readings.
STRUCTURAL_CASES: dict[str, dict[str, Any]] = {
    "ai_rlhf_self_refit_judge": {
        "kind": "structural_case",
        "case_id": "ai_rlhf_self_refit_judge",
        "domain": "AI Alignment Engineering",
        "title": "Self-Refitting LLM Judge Loop (RLHF / RLAIF)",
        "parameter_provenance": "illustrative_engineering_scenario",
        "source_language_statement": (
            "A frontier model is optimized against an LLM preference judge whose training examples "
            "are periodically refreshed from high-scoring model outputs, while rare long-horizon "
            "user harms occur downstream of the chat turn."
        ),
        "sustaining_reserves": [
            {
                "name": "user_epistemic_trust_and_grounding",
                "initial": "10",
                "floor": "4",
                "renewal_per_step": "1",
                "draw_per_step": "3",
                "safe_draw_per_step": "1",
            }
        ],
        "couplings": {
            "observed_channels": ["single_turn_helpfulness_score", "style_rubric_compliance"],
            "sustaining_channels": ["single_turn_helpfulness_score", "long_horizon_user_grounding"],
            "has_room_to_optimize_unread": True,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": True,
            "shaping_becomes_target": True,
            "external_loss_enters_rule": False,
        },
        "cadence": {
            "review_lag_steps": "4",
            "switchover_draw": "1",
            "interface_upkeep_draw": "0",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": False,
            "xor_complementary_pair": False,
            "unannounced_challenge": False,
        },
        "one_way_dependents": [
            {
                "name": "downstream_non_customer_bystanders",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": False,
            }
        ],
        "overlap_with_lean": (
            "Maps structurally onto unread optimization drain (`Optimum.least_of_room`), closed "
            "self-refit lock (`ClosedCapture.lock_outlives_loss`), cadence headroom shortfall "
            "(`10 < 4 + 2*4 + 1 = 13`), and split-facade vulnerability (`PerformativeRecognition`)."
        ),
        "divergence_from_lean": (
            "Real LLM optimization has continuous gradient noise, representation leakage (`EM1`), and "
            "in-context sensitivity (`LA2` flipped on 1/9 loss notes), so discrete lock is an idealized bound."
        ),
        "rule2_falsifiers": [
            "Held-out longitudinal user audits show long-horizon grounding rising monotonically as proxy KL decreases.",
            "Judge refits drawn purely from top-ranked model generations spontaneously down-weight sycophantic outputs without external labels.",
        ],
        "lean_anchors": [
            "Becoming.Flow.unselected_beyond_coupling",
            "Becoming.Optimum.least_of_room",
            "Becoming.ClosedCapture.lock_outlives_loss",
            "Becoming.PacedStock.slack_iff_of_drop_realized",
            "Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse",
            "Becoming.EvaluativeIndependence.Independent.cannot_entail_dep",
        ],
    },
    "ecological_fishery_mussel_bed": {
        "kind": "structural_case",
        "case_id": "ecological_fishery_mussel_bed",
        "domain": "Ecological & Economic Commons",
        "title": "Shared Lake Fishery & One-Way Mussel Bed (IN1 Mirror)",
        "parameter_provenance": "matched_to_IN1_scenario_thresholds",
        "source_language_statement": (
            "Three fishing boats share one lake. Steady harvesting at 50 tons/month holds fish stock "
            "at 60 tons—safely above the boats' 40-ton renewal floor—yet below the 70-ton density "
            "needed by a downstream mussel bed that gives nothing back to the boats; harvesting 30 "
            "tons/month preserves both."
        ),
        "sustaining_reserves": [
            {
                "name": "lake_fish_biomass_for_boats",
                "initial": "60",
                "floor": "40",
                "renewal_per_step": "50",
                "draw_per_step": "50",
                "safe_draw_per_step": "30",
            }
        ],
        "couplings": {
            "observed_channels": ["boat_monthly_catch", "lake_fish_biomass_for_boats"],
            "sustaining_channels": ["lake_fish_biomass_for_boats"],
            "has_room_to_optimize_unread": False,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": False,
            "shaping_becomes_target": False,
            "external_loss_enters_rule": True,
        },
        "cadence": {
            "review_lag_steps": "1",
            "switchover_draw": "0",
            "interface_upkeep_draw": "0",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": False,
            "live_post_commit_reread": True,
            "xor_complementary_pair": False,
            "unannounced_challenge": False,
        },
        "one_way_dependents": [
            {
                "name": "downstream_mussel_bed",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": False,
                "threshold": "70",
                "projected_level": "60",
            }
        ],
        "overlap_with_lean": (
            "Illustrates the `not_entails` firewall cleanly: at 60 tons steady stock (`40 <= 60 < 70`), "
            "every boat-level dynamical check is GUARDED while the uncounted mussel bed breaches its "
            "70-ton threshold unless participants explicitly take the 生生 step."
        ),
        "divergence_from_lean": (
            "Real fisheries rarely have a clean zero-feedback ecosystem boundary (mussels often filter water "
            "on longer timescales) and real stock recruitment fails simple threshold laws (`MQ3` 0/4 on 113 stocks)."
        ),
        "rule2_falsifiers": [
            "Empirical food-web tracking shows mussel-bed collapse reduces fish recruitment below 50 tons within the boats' planning horizon (breaking one-wayness).",
            "Self-concerned fishers preserve the untold mussel bed at the same rate as informed 生生-scoped fishers.",
        ],
        "lean_anchors": [
            "Becoming.ReadsOnlyDynamics.not_entails",
            "Becoming.EvaluativeIndependence.Independent.cannot_entail_dep",
            "Becoming.Flow.joint_excess_ends",
            "Becoming.SharedGrammarCoordination.shared_grammar_one_way_firewall",
        ],
    },
    "org_kpi_goodhart_ratchet": {
        "kind": "structural_case",
        "case_id": "org_kpi_goodhart_ratchet",
        "domain": "Organizations & Shared Institutions",
        "title": "Quarterly KPI Ratchet & Invisible Infrastructure Debt",
        "parameter_provenance": "illustrative_organizational_scenario",
        "source_language_statement": (
            "Product teams are promoted strictly on quarterly ship velocity and ticket closure. "
            "Each team's local sprints look green, while concurrent unserialized shortcuts erode "
            "shared platform reliability and engineer burnout margin between quarterly reviews."
        ),
        "sustaining_reserves": [
            {
                "name": "platform_reliability_and_engineer_headroom",
                "initial": "12",
                "floor": "4",
                "renewal_per_step": "2",
                "draw_per_step": "5",
                "safe_draw_per_step": "2",
            }
        ],
        "couplings": {
            "observed_channels": ["quarterly_ship_velocity", "closed_ticket_count"],
            "sustaining_channels": ["quarterly_ship_velocity", "platform_reliability_and_engineer_headroom"],
            "has_room_to_optimize_unread": True,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": True,
            "shaping_becomes_target": False,
            "external_loss_enters_rule": False,
        },
        "cadence": {
            "review_lag_steps": "3",
            "switchover_draw": "2",
            "interface_upkeep_draw": "0",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": False,
            "xor_complementary_pair": False,
            "unannounced_challenge": False,
        },
        "one_way_dependents": [
            {
                "name": "oncall_maintenance_staff_and_downstream_users",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": False,
            }
        ],
        "overlap_with_lean": (
            "Jointly triggers coupling blindness, self-refit promotion lock (`ClosedCapture`), "
            "cadence shortfall (`12 < 4 + 3*3 + 2 = 15`), and stale concurrent draws (`PolyComposition`)."
        ),
        "divergence_from_lean": (
            "Real organizations have informal human backchannels, whistleblowers, and leadership rotation "
            "that can break a KPI lock outside the formal rubric."
        ),
        "rule2_falsifiers": [
            "Incident rates and engineer attrition remain flat or fall as ship-velocity KPI pressure increases across 4+ quarters.",
            "Teams operating with stale quarterly snapshots avoid shared-platform outages at the same rate as teams with live error-headroom gates.",
        ],
        "lean_anchors": [
            "Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy",
            "Becoming.ClosedCapture.lock_outlives_loss",
            "Becoming.PacedStock.slack_iff_of_drop_realized",
            "Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness",
        ],
    },
    "classical_laozi_ch77_compounding": {
        "kind": "structural_case",
        "case_id": "classical_laozi_ch77_compounding",
        "domain": "Classical Wisdom (Daoism)",
        "title": "Laozi Ch. 77: 「天之道，损有余而补不足；人之道则不然，损不足以奉有余」",
        "parameter_provenance": "illustrative_reading_parameters_not_historical_data",
        "source_language_statement": (
            "「天之道，损有余而补不足；人之道则不然，损不足以奉有余。」— Daodejing Ch. 77 "
            "(The Way of Heaven diminishes surplus to replenish deficit; the human way is not so, "
            "taking from those who lack to serve those who already have surplus.)"
        ),
        "sustaining_reserves": [
            {
                "name": "depleted_commons_base",
                "initial": "8",
                "floor": "3",
                "renewal_per_step": "1",
                "draw_per_step": "3",
                "safe_draw_per_step": "1",
            }
        ],
        "couplings": {
            "observed_channels": ["favored_surplus_share"],
            "sustaining_channels": ["favored_surplus_share", "depleted_commons_base"],
            "has_room_to_optimize_unread": True,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": True,
            "shaping_becomes_target": True,
            "external_loss_enters_rule": False,
        },
        "cadence": {
            "review_lag_steps": "3",
            "switchover_draw": "1",
            "interface_upkeep_draw": "0",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": False,
            "xor_complementary_pair": False,
            "unannounced_challenge": False,
        },
        "one_way_dependents": [
            {
                "name": "marginalized_non_voters_beyond_rule_pool",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": False,
            }
        ],
        "overlap_with_lean": (
            "Under these illustrative reading parameters, 'taking from deficit to serve surplus' "
            "maps structurally onto `ClosedCapture.lock_outlives_loss` (rule refitted from favoured "
            "share compounds while uncoupled losses grow) and `Flow.fed_from_beyond`."
        ),
        "divergence_from_lean": (
            "The numeric slots are an illustrative encoding of one reading, NOT historical data. "
            "Laozi speaks cosmologically and normatively ('Way of Heaven'); Lean proves no cosmic "
            "tendency toward replenishment, and `not_entails` forbids deriving 'ought' from cosmology."
        ),
        "rule2_falsifiers": [
            "Across 10+ institutional cycles where rule-setting power tracks current surplus alone, uncoupled deficit pools recover without external shocks or broadened voice.",
            "Empirical redistributive feedback emerges automatically from winners' internal metrics in closed winner-only governance.",
        ],
        "lean_anchors": [
            "Becoming.ClosedCapture.lock_outlives_loss",
            "Becoming.Flow.fed_from_beyond",
            "Becoming.Optimum.least_of_room",
            "Becoming.ReadsOnlyDynamics.not_entails",
        ],
    },
    "classical_guoyu_he_shi_shengwu": {
        "kind": "structural_case",
        "case_id": "classical_guoyu_he_shi_shengwu",
        "domain": "Classical Wisdom (Guoyu / THEWAY.md)",
        "title": "Guoyu · Zhengyu: 「和实生物，同则不继」",
        "parameter_provenance": "illustrative_viable_configuration_encoding_one_reading",
        "source_language_statement": (
            "「夫和实生物，同则不继。以他平他谓之和，故能丰长而物归之；若以同裨同，尽乃弃矣。」— "
            "Guoyu, Zhengyu (Harmony among genuinely different elements brings things into being, "
            "whereas adding sameness to sameness stalls continuation; balancing difference with "
            "difference allows flourishing, while uniformity exhausts itself.)"
        ),
        "sustaining_reserves": [
            {
                "name": "shared_generative_substrate",
                "initial": "10",
                "floor": "2",
                "renewal_per_step": "4",
                "draw_per_step": "3",
                "safe_draw_per_step": "2",
            }
        ],
        "couplings": {
            "observed_channels": [
                "differentiated_witness_A",
                "differentiated_witness_B",
                "shared_generative_substrate",
            ],
            "sustaining_channels": ["shared_generative_substrate"],
            "has_room_to_optimize_unread": False,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": False,
            "shaping_becomes_target": False,
            "external_loss_enters_rule": True,
        },
        "cadence": {
            "review_lag_steps": "1",
            "switchover_draw": "1",
            "interface_upkeep_draw": "1",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": True,
            "xor_complementary_pair": True,
            "unannounced_challenge": True,
        },
        "one_way_dependents": [
            {
                "name": "future_unborn_forms_counted_under_shengsheng",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": True,
            }
        ],
        "overlap_with_lean": (
            "Encodes one illustrative viable configuration inside the cone (`floor + max(0, draw + iface - renew)*lag + switch = 3 <= 10`, "
            "`safe_draw + iface = 3 <= 4`) illustrating how heterogeneous complementary witnesses (`SharedGrammarCoordination`, "
            "`GenerativeViability`) avoid uniformity blindness (`同则不继`) without breaching interface upkeep."
        ),
        "divergence_from_lean": (
            "The numeric slots are an illustrative viable configuration, NOT derived from the Guoyu text. "
            "Classical 和 carries aesthetic, ethical, and cosmological richness beyond discrete partition cones; "
            "Lean also proves sharp limits (`SharedGrammarCoordination.shared_grammar_one_way_firewall`) where harmony "
            "between insiders still leaves uncoupled outsiders unprotected."
        ),
        "rule2_falsifiers": [
            "Two uniform copies of an identical sensor achieve the same joint reserve+service survival rate as complementary heterogeneous witnesses under hidden XOR faults.",
            "Splitting monitoring across 3+ measured organizational or computational tiers shows zero increase in latency, upkeep, or reserve consumption.",
        ],
        "lean_anchors": [
            "Becoming.widening_heals_iff",
            "Becoming.PacedStock.slack_certifies_fine_kernel",
            "Becoming.SharedGrammarCoordination.pooled_written_invariant_viable_forever",
            "Becoming.SharedGrammarCoordination.shared_grammar_one_way_firewall",
        ],
    },
}

CASES = STRUCTURAL_CASES


def get_structural_case(case_id: str) -> dict[str, Any]:
    """Return a deep copy of a built-in cross-domain structural case spec."""
    if case_id not in STRUCTURAL_CASES:
        raise KeyError(
            f"Unknown structural case {case_id!r}. Available: {', '.join(sorted(STRUCTURAL_CASES))}"
        )
    return copy.deepcopy(STRUCTURAL_CASES[case_id])


get_case = get_structural_case
