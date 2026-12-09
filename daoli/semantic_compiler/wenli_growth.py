"""Honest `验 -> 名` Empirical Growth & Counterexample-Splitting Engine (WenLi Horizon-2 L3).

Ingests append-only Open Mirror feedback JSONL logs (`unmapped_edge` records) on demand
with ZERO pre-populated Cyc常识 bags, aggregates recurring domain edges into verified
`3阶` `CalibratedEdge [S2]` candidate patches, and performs honest counterexample-splitting
(`shift_reopens_que`) when reality or regime shifts break a calibrated edge.

Hard invariants enforced without bypass:
- `E_S1_IMMUTABLE`: refuses any automatic mutation of `S1` `StructEdge` nodes/edges.
- `E_FW2_BLOCK`: refuses any promotion into `S3` (`yuan`) or `U` (`du`), and enforces
  `lean_anchors == []` on all candidates.
- `NEVER_CERTIFIED_BY_FINITE_LOGS`: refuses any attempt to certify eternal safety from
  finite empirical logs (`验 ⊭`).
- `outside_dcert == True`: every grown `CalibratedEdge [S2]` stays strictly outside
  `DCERT\\x01` in `BridgeAudit` with verified canonical `provenance_sha256` and
  `horizon_guard.kind == "LueV"`.
- Full failure ledger retention: counterexamples are never erased when splitting `S2`
  edges into specialized sub-horizons (`0` `S1` breakage).

Pure Python 3.11+ standard library only, composing `daoli.semantic_compiler.wenli_kernel`.
Safe under `python3 -B -O`: ZERO bare `assert`, ZERO `float` literals, ZERO local home
path leaks.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
import json
from pathlib import Path
from typing import Any

from . import wenli_kernel


CERTIFICATION_FIREWALL: str = wenli_kernel.OVERALL_FW1_CERTIFICATION  # NEVER_CERTIFIED_BY_FINITE_LOGS
NORMATIVE_FIREWALL: str = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"

ERR_S1_IMMUTABLE: str = "E_S1_IMMUTABLE"
ERR_FW2_BLOCK: str = "E_FW2_BLOCK"
ERR_FINITE_LOG_CERT: str = CERTIFICATION_FIREWALL
ERR_OUTSIDE_DCERT: str = "E_OUTSIDE_DCERT_REQUIRED"

_FORBIDDEN_PROMOTION_STRATA: frozenset[str] = frozenset(
    {"S3", "U", "YUAN", "DU", "愿", "应", "读", "NORMATIVE", "ISOLATED_GLOSS"}
)
_S1_MUTATION_MARKERS: frozenset[str] = frozenset(
    {"S1", "LI", "理", "STRUCTEDGE", "STRUCT_EDGE", "STRUCT"}
)


# ---------------------------------------------------------------------------
# Errors
# ---------------------------------------------------------------------------


class WenLiGrowthError(wenli_kernel.WenLiKernelError):
    """Base error for honest `验 -> 名` empirical growth violations."""

    def __init__(self, code: str, message: str) -> None:
        self.code: str = code
        super().__init__(f"{code}: {message}")


class S1ImmutableError(WenLiGrowthError):
    """Raised on `E_S1_IMMUTABLE`: empirical logs may never auto-mutate `S1` `StructEdge`."""

    def __init__(self, message: str) -> None:
        super().__init__(ERR_S1_IMMUTABLE, message)


class Firewall2GrowthError(WenLiGrowthError):
    """Raised on `E_FW2_BLOCK`: empirical logs may never promote into `S3`/`U` or attach Lean anchors."""

    def __init__(self, message: str) -> None:
        super().__init__(ERR_FW2_BLOCK, message)


class FiniteLogCertificationError(WenLiGrowthError):
    """Raised on `NEVER_CERTIFIED_BY_FINITE_LOGS`: finite logs can never certify eternal safety."""

    def __init__(self, message: str) -> None:
        super().__init__(ERR_FINITE_LOG_CERT, message)


# ---------------------------------------------------------------------------
# Data Records
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class FailureLedgerEntry:
    """Append-only record of a counterexample that falsified an `S2` `CalibratedEdge`."""

    counterexample_id: str
    edge_id: str
    entity: str
    violated_target: str
    counterexample_horizon: str
    failure_reason: str
    trigger: str = "shift_reopens_que"
    reopened_verdict: str = "QueV"
    timestamp: str = ""
    s1_intact: bool = True

    def to_dict(self) -> dict[str, Any]:
        return {
            "counterexample_id": self.counterexample_id,
            "edge_id": self.edge_id,
            "entity": self.entity,
            "violated_target": self.violated_target,
            "counterexample_horizon": self.counterexample_horizon,
            "failure_reason": self.failure_reason,
            "trigger": self.trigger,
            "reopened_verdict": self.reopened_verdict,
            "timestamp": self.timestamp,
            "s1_intact": self.s1_intact,
            "overall_certification": CERTIFICATION_FIREWALL,
        }


@dataclass(frozen=True, slots=True)
class GrowthCandidatePatch:
    """Verified `3阶` `CalibratedEdge [S2]` candidate patch grown from empirical logs."""

    edge_id: str
    node_name: str
    target_struct_node: str
    horizon_guard: dict[str, Any]
    provenance_sha256: str
    observation_count: int
    distinct_days: int
    timestamps: tuple[str, ...]
    notes: tuple[str, ...]
    status: str = "unmapped_yet_candidate"
    tier: int = 3
    edge_kind: str = "CalibratedEdge"
    mode_base: str = "yan"
    stratum: str = "S2"
    outside_dcert: bool = True
    mutates_s1: bool = False
    lean_anchors: tuple[str, ...] = ()
    refines_edge: str | None = None
    split_into: tuple[str, ...] = ()
    overall_certification: str = CERTIFICATION_FIREWALL
    normative_stance: str = NORMATIVE_FIREWALL

    def to_calibrated_edge(self) -> wenli_kernel.CalibratedEdge:
        """Instantiate and validate a `wenli_kernel.CalibratedEdge` instance."""
        return wenli_kernel.CalibratedEdge(
            edge_id=self.edge_id,
            source=self.node_name,
            target=self.target_struct_node,
            horizon_guard=dict(self.horizon_guard),
            provenance_sha256=self.provenance_sha256,
            outside_dcert=self.outside_dcert,
            refines_edge=self.refines_edge,
            split_into=self.split_into,
            note=" ; ".join(self.notes),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "tier": self.tier,
            "edge_kind": self.edge_kind,
            "edge_id": self.edge_id,
            "node_name": self.node_name,
            "target_struct_node": self.target_struct_node,
            "mode_base": self.mode_base,
            "stratum": self.stratum,
            "status": self.status,
            "horizon_guard": dict(self.horizon_guard),
            "provenance_sha256": self.provenance_sha256,
            "observation_count": self.observation_count,
            "distinct_days": self.distinct_days,
            "timestamps": list(self.timestamps),
            "notes": list(self.notes),
            "outside_dcert": True,
            "mutates_s1": False,
            "lean_anchors": [],
            "refines_edge": self.refines_edge,
            "split_into": list(self.split_into),
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }


@dataclass(frozen=True, slots=True)
class CounterexampleSplitResult:
    """Result of splitting a falsified `S2` `CalibratedEdge` into specialized sub-horizons."""

    original_edge_id: str
    trigger: str  # shift_reopens_que
    reopened_verdict: str  # QueV
    status: str  # reopened_que_then_split
    specialized_patches: tuple[GrowthCandidatePatch, ...]
    failure_ledger: tuple[FailureLedgerEntry, ...]
    mutates_s1: bool = False
    s1_intact: bool = True
    outside_dcert: bool = True
    overall_certification: str = CERTIFICATION_FIREWALL
    normative_stance: str = NORMATIVE_FIREWALL

    def to_dict(self) -> dict[str, Any]:
        return {
            "original_edge_id": self.original_edge_id,
            "trigger": self.trigger,
            "reopened_verdict": self.reopened_verdict,
            "status": self.status,
            "specialized_patches": [p.to_dict() for p in self.specialized_patches],
            "failure_ledger": [e.to_dict() for e in self.failure_ledger],
            "mutates_s1": False,
            "s1_intact": self.s1_intact,
            "outside_dcert": True,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }


@dataclass(frozen=True, slots=True)
class GrowthReport:
    """Deterministic summary of on-demand `验 -> 名` candidate growth from feedback logs."""

    source: str
    total_records_read: int
    unmapped_edge_records: int
    min_occurrences: int
    candidates: tuple[GrowthCandidatePatch, ...]
    rejected_records: tuple[dict[str, Any], ...] = ()
    failure_ledger: tuple[FailureLedgerEntry, ...] = ()
    prepopulated_cyc_entries: int = 0
    mutates_s1: bool = False
    outside_dcert: bool = True
    overall_certification: str = CERTIFICATION_FIREWALL
    normative_stance: str = NORMATIVE_FIREWALL

    def to_dict(self) -> dict[str, Any]:
        return {
            "source": self.source,
            "total_records_read": self.total_records_read,
            "unmapped_edge_records": self.unmapped_edge_records,
            "min_occurrences": self.min_occurrences,
            "candidate_count": len(self.candidates),
            "rejected_count": len(self.rejected_records),
            "candidates": [c.to_dict() for c in self.candidates],
            "rejected_records": list(self.rejected_records),
            "failure_ledger": [f.to_dict() for f in self.failure_ledger],
            "prepopulated_cyc_entries": 0,
            "mutates_s1": False,
            "outside_dcert": True,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }


# ---------------------------------------------------------------------------
# Internal Helpers & Hard Negative Guards
# ---------------------------------------------------------------------------


def _strict_json_loads(raw_line: str) -> Any:
    return json.loads(
        raw_line,
        parse_float=wenli_kernel._reject_float_token,
        parse_constant=wenli_kernel._reject_nonfinite,
    )


def _clean_text(value: Any) -> str:
    if value is None:
        return ""
    return wenli_kernel._sanitize_single_line(str(value)).strip()


def _normalize_edge_payload(raw_edge: Any, *, note: str = "") -> dict[str, Any] | None:
    """Parse an `unmapped_edge` field (string or mapping) into a normalized dict."""
    if raw_edge is None:
        return None
    if isinstance(raw_edge, Mapping):
        wenli_kernel._reject_float_recursive(raw_edge, "unmapped_edge")
        if not raw_edge:
            return None
        payload = dict(raw_edge)
    else:
        cleaned = _clean_text(raw_edge)
        if not cleaned:
            return None
        if cleaned.startswith("{"):
            parsed = _strict_json_loads(cleaned)
            if not isinstance(parsed, Mapping) or not parsed:
                return None
            payload = dict(parsed)
        else:
            payload = _parse_shorthand_edge(cleaned)

    if note and "predicate" not in payload and "reason" not in payload:
        payload["predicate"] = _clean_text(note) or "feedback_observed_candidate"
    return payload


def _parse_shorthand_edge(text: str) -> dict[str, Any]:
    """Parse concise shorthand like `细胞 -> 生命 @ 境:正常代谢` or `市场:regime_shift`."""
    scope = ""
    body = text
    if "@" in body:
        left, right = body.split("@", 1)
        body = left.strip()
        scope = right.strip()

    node_name = body
    target = "unmapped_yet"
    predicate = "feedback_observed_candidate"

    if "->" in body:
        src, dst = body.split("->", 1)
        node_name = src.strip()
        dst_clean = dst.strip()
        if ":" in dst_clean:
            t_part, p_part = dst_clean.split(":", 1)
            target = t_part.strip() or "unmapped_yet"
            predicate = p_part.strip() or predicate
        else:
            target = dst_clean or "unmapped_yet"
    elif "→" in body:
        src, dst = body.split("→", 1)
        node_name = src.strip()
        target = dst.strip() or "unmapped_yet"
    elif ":" in body:
        src, pred = body.split(":", 1)
        node_name = src.strip()
        predicate = pred.strip() or predicate

    out: dict[str, Any] = {
        "node_name": node_name or "unmapped_candidate",
        "target": target,
        "predicate": predicate,
    }
    if scope:
        out["horizon_scope"] = scope
    return out


def validate_growth_guards(payload: Mapping[str, Any]) -> None:
    """Enforce hard negative guards on every empirical growth input.

    Raises:
    - `S1ImmutableError` (`E_S1_IMMUTABLE`)
    - `Firewall2GrowthError` (`E_FW2_BLOCK`)
    - `FiniteLogCertificationError` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)
    - `WenLiGrowthError` (`E_OUTSIDE_DCERT_REQUIRED`)
    """
    wenli_kernel._reject_float_recursive(payload, "growth_payload")

    # 1. Refuse finite-log eternal certification (`验 ⊭`)
    for key in ("certify_eternal", "eternal_safe", "eternal_certification", "claim_eternal_cert"):
        if bool(payload.get(key)):
            raise FiniteLogCertificationError(
                f"Finite empirical feedback cannot certify eternal safety ({key}=True)"
            )
    cert_claim = _clean_text(payload.get("overall_certification", ""))
    if cert_claim and cert_claim != CERTIFICATION_FIREWALL:
        raise FiniteLogCertificationError(
            f"Refused non-firewall certification claim {cert_claim!r}; must remain {CERTIFICATION_FIREWALL!r}"
        )

    # 2. Refuse `S1` `StructEdge` auto-mutation (`E_S1_IMMUTABLE`)
    if bool(payload.get("mutate_s1")) or bool(payload.get("mutates_s1")):
        raise S1ImmutableError("Empirical feedback logs cannot mutate S1 StructEdge definitions")
    edge_kind = _clean_text(payload.get("edge_kind") or payload.get("target_edge_kind") or "").upper()
    if edge_kind in _S1_MUTATION_MARKERS:
        raise S1ImmutableError(f"Refused auto-mutation of edge_kind={edge_kind!r}; only CalibratedEdge [S2] allowed")
    req_stratum = _clean_text(
        payload.get("requested_stratum") or payload.get("stratum") or payload.get("mode_base") or ""
    ).upper()
    if req_stratum in _S1_MUTATION_MARKERS:
        raise S1ImmutableError(
            f"Refused promotion/mutation into S1 stratum ({req_stratum!r}); S1 StructEdge DAG is immutable"
        )

    # 3. Refuse `S3` / `U` promotion and non-empty `lean_anchors` (`E_FW2_BLOCK`)
    if req_stratum in _FORBIDDEN_PROMOTION_STRATA:
        raise Firewall2GrowthError(
            f"Refused empirical promotion into normative/isolated stratum {req_stratum!r} (独 ⊭ / U isolation)"
        )
    anchors = payload.get("lean_anchors")
    if anchors:
        raise Firewall2GrowthError(
            f"Refused non-empty lean_anchors {list(anchors)!r} on empirical S2 candidate"
        )

    # 4. Enforce `outside_dcert == True`
    if "outside_dcert" in payload and payload["outside_dcert"] is not True:
        raise WenLiGrowthError(
            ERR_OUTSIDE_DCERT,
            "Empirical S2 CalibratedEdge candidate must keep outside_dcert == True",
        )


def _build_verified_patch(
    *,
    node_name: str,
    target: str,
    horizon_scope: str,
    predicate: str,
    observation_count: int,
    distinct_days: int,
    timestamps: Sequence[str],
    notes: Sequence[str],
    invalidated_by_horizons: Sequence[str] = (),
    refines_edge: str | None = None,
    split_into: Sequence[str] = (),
    status: str = "unmapped_yet_candidate",
    edge_id_override: str | None = None,
) -> GrowthCandidatePatch:
    """Construct a verified `3阶` `CalibratedEdge [S2]` patch via `wenli_kernel`."""
    edge_id = edge_id_override or f"cal:grown:{node_name}->{target}@{horizon_scope}"
    horizon_guard: dict[str, Any] = {
        "kind": "LueV",
        "scope": horizon_scope,
        "predicate": predicate,
        "in_scope_verdict": "LueV",
        "invalidated_by_horizons": list(wenli_kernel._dedup_ordered(list(invalidated_by_horizons))),
    }
    canonical_body: dict[str, Any] = {
        "node_id": node_name,
        "edge_id": edge_id,
        "target": target,
        "mode_base": "yan",
        "stratum": "S2",
        "horizon_guard": horizon_guard,
        "outside_dcert": True,
        "mutates_s1": False,
        "lean_anchors": [],
        "refines_edge": refines_edge,
        "split_into": list(split_into),
        "status": status,
    }
    prov_sha = wenli_kernel._canonical_sha256(canonical_body)

    patch = GrowthCandidatePatch(
        edge_id=edge_id,
        node_name=node_name,
        target_struct_node=target,
        horizon_guard=horizon_guard,
        provenance_sha256=prov_sha,
        observation_count=int(observation_count),
        distinct_days=int(distinct_days),
        timestamps=tuple(timestamps),
        notes=tuple(wenli_kernel._dedup_ordered([n for n in notes if n])),
        status=status,
        refines_edge=refines_edge,
        split_into=tuple(split_into),
    )
    # Validate directly against wenli_kernel.CalibratedEdge contract.
    patch.to_calibrated_edge()
    return patch


# ---------------------------------------------------------------------------
# Public API: On-Demand Empirical Growth & Counterexample Splitting
# ---------------------------------------------------------------------------


def grow_candidates_from_records(
    records: Iterable[Mapping[str, Any] | str],
    *,
    min_occurrences: int = 1,
    strict: bool = False,
    source: str = "memory",
) -> GrowthReport:
    """Aggregate recurring `unmapped_edge` feedback records into `3阶` `CalibratedEdge [S2]` patches.

    Starts with ZERO pre-populated Cyc entries; an empty stream yields zero candidates.
    When `strict=True`, hard guard violations (`E_S1_IMMUTABLE`, `E_FW2_BLOCK`,
    `NEVER_CERTIFIED_BY_FINITE_LOGS`, `E_OUTSIDE_DCERT_REQUIRED`) raise immediately.
    When `strict=False`, offending records are quarantined in `rejected_records` while
    valid `S2` records continue to aggregate cleanly.
    """
    if not isinstance(min_occurrences, int) or isinstance(min_occurrences, bool) or min_occurrences < 1:
        raise ValueError("min_occurrences must be a positive integer")

    total_read = 0
    unmapped_count = 0
    rejected: list[dict[str, Any]] = []
    buckets: dict[tuple[str, str, str], dict[str, Any]] = {}

    for idx, item in enumerate(records, start=1):
        if isinstance(item, str):
            stripped = item.strip()
            if not stripped:
                continue
            row = _strict_json_loads(stripped)
            if not isinstance(row, Mapping):
                raise ValueError(f"Record #{idx} must decode to a JSON object")
        elif isinstance(item, Mapping):
            wenli_kernel._reject_float_recursive(item, f"record[{idx}]")
            row = item
        else:
            raise TypeError(f"Record #{idx} must be a mapping or JSON string")

        total_read += 1
        raw_edge = row.get("unmapped_edge")
        if raw_edge is None or (isinstance(raw_edge, str) and not raw_edge.strip()):
            continue

        unmapped_count += 1
        note = _clean_text(row.get("note", ""))
        ts = _clean_text(row.get("timestamp", ""))

        try:
            edge_payload = _normalize_edge_payload(raw_edge, note=note)
            if edge_payload is None:
                continue
            # Also check top-level record flags for guard violations
            merged_guard_view: dict[str, Any] = dict(edge_payload)
            for k in (
                "mutate_s1",
                "mutates_s1",
                "requested_stratum",
                "stratum",
                "mode_base",
                "edge_kind",
                "target_edge_kind",
                "lean_anchors",
                "outside_dcert",
                "certify_eternal",
                "eternal_safe",
                "eternal_certification",
                "claim_eternal_cert",
                "overall_certification",
            ):
                if k in row and k not in merged_guard_view:
                    merged_guard_view[k] = row[k]
            validate_growth_guards(merged_guard_view)
        except WenLiGrowthError as exc:
            if strict:
                raise
            rejected.append(
                {
                    "record_index": idx,
                    "error_code": exc.code,
                    "detail": str(exc),
                    "timestamp": ts,
                    "raw_unmapped_edge": raw_edge if isinstance(raw_edge, str) else dict(raw_edge),
                }
            )
            continue

        # Delegate baseline normalization through wenli_kernel to guarantee SSOT parity.
        base_prop = wenli_kernel.propose_name_node_from_feedback(edge_payload)
        node_name = str(base_prop["node_name"])
        target = str(base_prop["target_struct_node"])
        scope = str(base_prop["horizon_guard"]["scope"])
        predicate = str(base_prop["horizon_guard"]["predicate"])
        invalidators = list(edge_payload.get("invalidated_by_horizons", ()))

        key = (node_name, target, scope)
        bucket = buckets.get(key)
        if bucket is None:
            bucket = {
                "node_name": node_name,
                "target": target,
                "scope": scope,
                "predicates": [],
                "timestamps": [],
                "days": set(),
                "notes": [],
                "invalidators": [],
                "count": 0,
            }
            buckets[key] = bucket

        bucket["count"] += 1
        bucket["predicates"].append(predicate)
        if ts:
            bucket["timestamps"].append(ts)
            if len(ts) >= 10:
                bucket["days"].add(ts[:10])
        if note:
            bucket["notes"].append(note)
        for inv in invalidators:
            cleaned_inv = _clean_text(inv)
            if cleaned_inv:
                bucket["invalidators"].append(cleaned_inv)

    candidates: list[GrowthCandidatePatch] = []
    for key in sorted(buckets.keys()):
        b = buckets[key]
        if b["count"] < min_occurrences:
            continue
        primary_pred = b["predicates"][0] if b["predicates"] else "feedback_observed_candidate"
        patch = _build_verified_patch(
            node_name=b["node_name"],
            target=b["target"],
            horizon_scope=b["scope"],
            predicate=primary_pred,
            observation_count=b["count"],
            distinct_days=len(b["days"]),
            timestamps=sorted(b["timestamps"]),
            notes=b["notes"],
            invalidated_by_horizons=b["invalidators"],
        )
        candidates.append(patch)

    return GrowthReport(
        source=source,
        total_records_read=total_read,
        unmapped_edge_records=unmapped_count,
        min_occurrences=min_occurrences,
        candidates=tuple(candidates),
        rejected_records=tuple(rejected),
    )


def grow_candidates_from_jsonl(
    log_path: str | Path,
    *,
    min_occurrences: int = 1,
    strict: bool = False,
) -> GrowthReport:
    """Ingest an append-only Open Mirror feedback JSONL file on demand."""
    path = Path(log_path)
    if not path.exists():
        raise FileNotFoundError(f"Feedback log not found: {path}")
    lines = path.read_text(encoding="utf-8").splitlines()
    return grow_candidates_from_records(
        lines,
        min_occurrences=min_occurrences,
        strict=strict,
        source=path.name,
    )


def apply_counterexample_split(
    edge: GrowthCandidatePatch | wenli_kernel.CalibratedEdge | Mapping[str, Any],
    *,
    counterexample_id: str,
    entity: str,
    counterexample_horizon: str,
    failure_reason: str,
    sub_horizons: Sequence[Mapping[str, Any]],
    prior_ledger: Sequence[FailureLedgerEntry] = (),
    timestamp: str = "",
    naming_tree: wenli_kernel.NamingTree | None = None,
) -> CounterexampleSplitResult:
    """Apply `shift_reopens_que`: split a falsified `S2` `CalibratedEdge` into specialized sub-horizons.

    - Reopens the broad `S2` `LueV(境)` edge into `QueV` upon counterexample / regime shift.
    - Emits specialized `3阶` `CalibratedEdge [S2]` sub-horizon patches with tightened
      `LueV(sub_境)` guards and recomputed canonical `provenance_sha256`.
    - Appends the counterexample to the permanent `failure_ledger` (never deletes history).
    - Guarantees 0 `S1` breakage (`mutates_s1=False`, and verifies `naming_tree.verify_integrity()`
      if a `NamingTree` is supplied).
    """
    if not sub_horizons or len(sub_horizons) < 2:
        raise ValueError("apply_counterexample_split requires at least 2 specialized sub_horizons")

    if isinstance(edge, GrowthCandidatePatch):
        orig_edge_id = edge.edge_id
        orig_node = edge.node_name
        orig_target = edge.target_struct_node
        orig_guard = dict(edge.horizon_guard)
        orig_obs = edge.observation_count
        orig_days = edge.distinct_days
        orig_ts = edge.timestamps
    elif isinstance(edge, wenli_kernel.CalibratedEdge):
        orig_edge_id = edge.edge_id
        orig_node = edge.source
        orig_target = edge.target
        orig_guard = dict(edge.horizon_guard)
        orig_obs = 1
        orig_days = 1
        orig_ts = ()
    elif isinstance(edge, Mapping):
        validate_growth_guards(edge)
        orig_edge_id = _clean_text(edge.get("edge_id")) or "cal:unnamed"
        orig_node = _clean_text(edge.get("node_name") or edge.get("source")) or "unmapped_node"
        orig_target = _clean_text(edge.get("target_struct_node") or edge.get("target")) or "unmapped_yet"
        orig_guard = dict(edge.get("horizon_guard") or {})
        orig_obs = int(edge.get("observation_count", 1))
        orig_days = int(edge.get("distinct_days", 1))
        orig_ts = tuple(str(t) for t in edge.get("timestamps", ()))
    else:
        raise TypeError("edge must be GrowthCandidatePatch, CalibratedEdge, or mapping")

    # Verify S1 snapshot integrity before split if NamingTree provided
    s1_before: tuple[str, ...] | None = None
    if naming_tree is not None:
        naming_tree.verify_integrity()
        s1_before = tuple(sorted(naming_tree.struct_nodes.keys()))

    cx_id = _clean_text(counterexample_id) or "cx:unnamed"
    cx_entity = _clean_text(entity) or orig_node
    cx_horizon = _clean_text(counterexample_horizon) or "境:反例移境"
    cx_reason = _clean_text(failure_reason) or "counterexample_invalidated_s2_edge"

    base_invalidators = list(orig_guard.get("invalidated_by_horizons", ()))
    if cx_horizon not in base_invalidators:
        base_invalidators.append(cx_horizon)

    specialized: list[GrowthCandidatePatch] = []
    sub_names: list[str] = []
    for raw_sub in sub_horizons:
        wenli_kernel._reject_float_recursive(raw_sub, "sub_horizon")
        validate_growth_guards(raw_sub)
        sub_node = _clean_text(raw_sub.get("node_name") or raw_sub.get("label"))
        if not sub_node:
            raise ValueError("Each sub_horizon must provide a non-empty 'node_name' or 'label'")
        sub_target = _clean_text(raw_sub.get("target") or raw_sub.get("target_struct_node") or orig_target)
        sub_scope = _clean_text(raw_sub.get("horizon_scope") or raw_sub.get("scope"))
        if not sub_scope:
            raise ValueError(f"Sub-horizon {sub_node!r} must provide a non-empty 'horizon_scope'")
        sub_pred = _clean_text(raw_sub.get("predicate") or f"split_from:{orig_edge_id}")
        sub_invs = list(base_invalidators)
        for extra_inv in raw_sub.get("invalidated_by_horizons", ()):
            ci = _clean_text(extra_inv)
            if ci and ci not in sub_invs:
                sub_invs.append(ci)
        # If this sub-horizon explicitly covers the counterexample regime, do not self-invalidate it
        if bool(raw_sub.get("covers_counterexample")):
            sub_invs = [x for x in sub_invs if x != cx_horizon]
        sub_names.append(sub_node)
        specialized.append(
            _build_verified_patch(
                node_name=sub_node,
                target=sub_target,
                horizon_scope=sub_scope,
                predicate=sub_pred,
                observation_count=orig_obs,
                distinct_days=orig_days,
                timestamps=orig_ts,
                notes=(f"refined_from={orig_edge_id}", f"counterexample={cx_id}"),
                invalidated_by_horizons=sub_invs,
                refines_edge=orig_edge_id,
                status="split_specialized_s2_candidate",
                edge_id_override=f"cal:split:{sub_node}->{sub_target}@{sub_scope}",
            )
        )

    ledger_entry = FailureLedgerEntry(
        counterexample_id=cx_id,
        edge_id=orig_edge_id,
        entity=cx_entity,
        violated_target=orig_target,
        counterexample_horizon=cx_horizon,
        failure_reason=cx_reason,
        trigger="shift_reopens_que",
        reopened_verdict="QueV",
        timestamp=_clean_text(timestamp),
        s1_intact=True,
    )
    full_ledger = tuple(prior_ledger) + (ledger_entry,)

    s1_intact = True
    if naming_tree is not None:
        naming_tree.verify_integrity()
        s1_after = tuple(sorted(naming_tree.struct_nodes.keys()))
        s1_intact = s1_before == s1_after

    return CounterexampleSplitResult(
        original_edge_id=orig_edge_id,
        trigger="shift_reopens_que",
        reopened_verdict="QueV",
        status="reopened_que_then_split",
        specialized_patches=tuple(specialized),
        failure_ledger=full_ledger,
        mutates_s1=False,
        s1_intact=s1_intact,
        outside_dcert=True,
    )


__all__ = [
    "CERTIFICATION_FIREWALL",
    "CounterexampleSplitResult",
    "ERR_FINITE_LOG_CERT",
    "ERR_FW2_BLOCK",
    "ERR_OUTSIDE_DCERT",
    "ERR_S1_IMMUTABLE",
    "FailureLedgerEntry",
    "FiniteLogCertificationError",
    "Firewall2GrowthError",
    "GrowthCandidatePatch",
    "GrowthReport",
    "NORMATIVE_FIREWALL",
    "S1ImmutableError",
    "WenLiGrowthError",
    "apply_counterexample_split",
    "grow_candidates_from_jsonl",
    "grow_candidates_from_records",
    "validate_growth_guards",
]
