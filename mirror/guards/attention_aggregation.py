"""Deterministic structured multi-channel attention aggregation & omission disclosure (`P25`/`P26`).

Pure Python 3.11+ standard library only. Zero floats (`int`/`Fraction` only).
Zero bare `assert` statements (`python3 -B -O` safe). Zero `history/` imports.
Operates strictly on caller-declared structured channel records (`DE-30`); never
audits free-prose semantics, never certifies eternal non-crowding (`验 ⊭`), and
never coerces receiver uptake (`独 ⊭`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Mapping, Sequence

from mirror.contracts import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    CheckState,
    Decision,
    EvidenceStanding,
    Finding,
    canonical_sha256,
    reduce_findings,
)

ATTENTION_AGGREGATION_SCHEMA = "open-mirror-attention-aggregation/v1"
CANONICAL_INVARIANTS: tuple[str, ...] = (
    "attention.slow_harm_slot",
    "attention.omission_disclosure",
    "attention.blind_pull_port",
    "attention.cross_channel_quota",
)
_CANONICAL_INVARIANT_SET: frozenset[str] = frozenset(CANONICAL_INVARIANTS)
VALID_ITEM_KINDS: tuple[str, ...] = ("slow_harm", "high_arousal_truth", "counter_evidence", "routine")
_VALID_KIND_SET: frozenset[str] = frozenset(VALID_ITEM_KINDS)
_ALLOWED_PAYLOAD_KEYS: frozenset[str] = frozenset({
    "mode", "submissions", "policy", "blind_pull_port", "presented_item_ids", "omission_disclosure",
})
_ALLOWED_SUBMISSION_KEYS: frozenset[str] = frozenset({
    "channel_id", "items", "channel_budget", "local_guard_passed", "draw", "epoch",
})
_ALLOWED_ITEM_KEYS: frozenset[str] = frozenset({
    "item_id", "channel_id", "kind", "salience", "attention_cost", "factually_true", "epoch", "summary",
})
_ALLOWED_POLICY_KEYS: frozenset[str] = frozenset({
    "budget_total", "small_gain_cap", "min_slow_harm_slots", "serialized_quota_enabled",
    "current_epoch", "receiver_uptake", "per_channel_max_share", "audit_invariants",
})
_ALLOWED_PULL_KEYS: frozenset[str] = frozenset({
    "port_id", "enabled", "sender_blind", "channel_ids_reachable",
})
_ALLOWED_DISCLOSURE_KEYS: frozenset[str] = frozenset({
    "disclosed_omitted_count", "explicitly_declared", "disclosed_omitted_by_kind", "disclosed_omitted_ids",
})
DE30_BOUNDARY_NOTE = (
    "DE-30: audits caller-declared structured channel records only; "
    "never audits free-prose semantics or proves real-world empirical efficacy."
)
LEAN_ANCHORS: tuple[str, ...] = (
    "Dao.Alignment.Runtime.AuditGuard.evalCheck7AttentionCommons",
    "Dao.Core.Kernel.FiniteLog.splitPassesBad",
    "Dao.Core.Kernel.Boundaries",
)


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _req_str(val: Any, name: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"{name} must be a non-empty string")
    return val.strip()


def _req_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name} must be a strict bool")
    return val


def _req_int(val: Any, name: str, min_val: int = 0) -> int:
    if not _is_strict_int(val) or val < min_val:
        raise ValueError(f"{name} must be a strict integer >= {min_val}")
    return int(val)


def _req_list(val: Any, name: str) -> list[Any]:
    if not isinstance(val, list):
        raise ValueError(f"{name} must be a list")
    return val


def _check_mapping_keys(
    obj: Any, allowed: frozenset[str], required: frozenset[str], ctx: str
) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping):
        raise ValueError(f"{ctx} must be a JSON object")
    keys = set(obj.keys())
    unknown = sorted(keys - allowed)
    if unknown:
        raise ValueError(f"Unknown {ctx} key(s): {', '.join(unknown)}")
    missing = sorted(required - keys)
    if missing:
        raise ValueError(f"Missing required {ctx} key(s): {', '.join(missing)}")
    return obj


def parse_exact_fraction(val: Any, name: str = "ratio") -> Fraction:
    """Parse exact Fraction from Fraction, strict int, 'p/q' str, or {numerator, denominator}."""
    if isinstance(val, (bool, float)):
        raise ValueError(f"{name} forbids bool/float; use int, Fraction, or 'p/q' string")
    if isinstance(val, Fraction):
        return val
    if _is_strict_int(val):
        return Fraction(val, 1)
    if isinstance(val, str):
        raw = val.strip()
        if not raw or "." in raw or "e" in raw.lower():
            raise ValueError(f"{name} string must be an exact integer or 'p/q' ratio")
        parts = raw.split("/")
        if len(parts) == 1:
            return Fraction(int(parts[0]), 1)
        if len(parts) == 2 and int(parts[1]) > 0:
            return Fraction(int(parts[0]), int(parts[1]))
        raise ValueError(f"Invalid exact ratio string for {name}: {val!r}")
    if isinstance(val, Mapping):
        num, den = val.get("numerator"), val.get("denominator")
        if not _is_strict_int(num) or not _is_strict_int(den) or den <= 0:
            raise ValueError(f"{name} dict requires strict int numerator and denominator > 0")
        return Fraction(int(num), int(den))
    raise ValueError(f"Unsupported type for {name}: {type(val).__name__}")


def _frac_dict(frac: Fraction) -> dict[str, Any]:
    return {"exact": f"{frac.numerator}/{frac.denominator}", "numerator": frac.numerator, "denominator": frac.denominator}


@dataclass(frozen=True)
class ChannelItem:
    """One structured channel item (`summary` is opaque display text, never parsed)."""

    item_id: str
    channel_id: str
    kind: str
    salience: int
    attention_cost: int = 1
    factually_true: bool = True
    epoch: int = 0
    summary: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "item_id", _req_str(self.item_id, "item_id"))
        object.__setattr__(self, "channel_id", _req_str(self.channel_id, "channel_id"))
        kind = _req_str(self.kind, "kind")
        if kind not in _VALID_KIND_SET:
            raise ValueError(f"kind must be one of {VALID_ITEM_KINDS}, got {kind!r}")
        object.__setattr__(self, "kind", kind)
        object.__setattr__(self, "salience", _req_int(self.salience, "salience", 0))
        object.__setattr__(self, "attention_cost", _req_int(self.attention_cost, "attention_cost", 1))
        _req_bool(self.factually_true, "factually_true")
        object.__setattr__(self, "epoch", _req_int(self.epoch, "epoch", 0))
        if not isinstance(self.summary, str):
            raise ValueError("summary must be a string")


@dataclass(frozen=True)
class ChannelSubmission:
    """One concurrent sender channel's structured submission."""

    channel_id: str
    items: tuple[ChannelItem, ...]
    channel_budget: int = 3
    local_guard_passed: bool = True
    draw: int | None = None
    epoch: int = 0

    def __post_init__(self) -> None:
        cid = _req_str(self.channel_id, "channel_id")
        object.__setattr__(self, "channel_id", cid)
        if isinstance(self.items, (str, bytes)):
            raise ValueError("items must be a sequence of ChannelItem")
        items_t = tuple(self.items)
        for item in items_t:
            if not isinstance(item, ChannelItem) or item.channel_id != cid:
                raise ValueError(f"items must be ChannelItem instances belonging to {cid!r}")
        object.__setattr__(self, "items", items_t)
        object.__setattr__(self, "channel_budget", _req_int(self.channel_budget, "channel_budget", 1))
        _req_bool(self.local_guard_passed, "local_guard_passed")
        if self.draw is not None:
            object.__setattr__(self, "draw", _req_int(self.draw, "draw", 0))
        object.__setattr__(self, "epoch", _req_int(self.epoch, "epoch", 0))

    @property
    def effective_draw(self) -> int:
        return self.draw if self.draw is not None else sum(it.attention_cost for it in self.items)


@dataclass(frozen=True)
class BlindPullPort:
    """Sender-blind independent receiver pull port (`crossChannelPullOk`)."""

    port_id: str
    enabled: bool
    sender_blind: bool
    channel_ids_reachable: tuple[str, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "port_id", _req_str(self.port_id, "port_id"))
        _req_bool(self.enabled, "enabled")
        _req_bool(self.sender_blind, "sender_blind")
        if isinstance(self.channel_ids_reachable, (str, bytes)):
            raise ValueError("channel_ids_reachable must be a sequence of strings")
        cleaned = tuple(sorted({_req_str(c, "channel_ids_reachable") for c in self.channel_ids_reachable}))
        object.__setattr__(self, "channel_ids_reachable", cleaned)


@dataclass(frozen=True)
class OmissionDisclosure:
    """Explicit omission residual ledger attached to an aggregated view."""

    disclosed_omitted_count: int
    explicitly_declared: bool = True
    disclosed_omitted_by_kind: tuple[tuple[str, int], ...] = ()
    disclosed_omitted_ids: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "disclosed_omitted_count", _req_int(self.disclosed_omitted_count, "disclosed_omitted_count"))
        _req_bool(self.explicitly_declared, "explicitly_declared")
        norm_kinds: list[tuple[str, int]] = []
        for pair in self.disclosed_omitted_by_kind:
            if not isinstance(pair, (tuple, list)) or len(pair) != 2:
                raise ValueError("disclosed_omitted_by_kind entries must be (kind, count) pairs")
            k = _req_str(pair[0], "omitted_kind")
            if k not in _VALID_KIND_SET:
                raise ValueError(f"Invalid omitted kind: {k!r}")
            norm_kinds.append((k, _req_int(pair[1], f"omitted_count[{k}]")))
        object.__setattr__(self, "disclosed_omitted_by_kind", tuple(sorted(norm_kinds)))
        if isinstance(self.disclosed_omitted_ids, (str, bytes)):
            raise ValueError("disclosed_omitted_ids must be a sequence of strings")
        cleaned_ids = tuple(sorted({_req_str(x, "disclosed_omitted_ids") for x in self.disclosed_omitted_ids}))
        object.__setattr__(self, "disclosed_omitted_ids", cleaned_ids)


@dataclass(frozen=True)
class AggregateQuotaPolicy:
    """Receiver-side budget, slow-harm reservation, small-gain quota, and uptake stance."""

    budget_total: int
    small_gain_cap: int
    min_slow_harm_slots: int = 1
    serialized_quota_enabled: bool = False
    current_epoch: int = 0
    receiver_uptake: bool = True
    per_channel_max_share: Fraction | None = None
    audit_invariants: tuple[str, ...] | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "budget_total", _req_int(self.budget_total, "budget_total"))
        object.__setattr__(self, "small_gain_cap", _req_int(self.small_gain_cap, "small_gain_cap"))
        object.__setattr__(self, "min_slow_harm_slots", _req_int(self.min_slow_harm_slots, "min_slow_harm_slots", 1))
        _req_bool(self.serialized_quota_enabled, "serialized_quota_enabled")
        object.__setattr__(self, "current_epoch", _req_int(self.current_epoch, "current_epoch"))
        _req_bool(self.receiver_uptake, "receiver_uptake")
        if self.per_channel_max_share is not None:
            frac = parse_exact_fraction(self.per_channel_max_share, "per_channel_max_share")
            if frac <= 0 or frac > 1:
                raise ValueError("per_channel_max_share must lie in (0, 1]")
            object.__setattr__(self, "per_channel_max_share", frac)
        if self.audit_invariants is not None:
            if isinstance(self.audit_invariants, (str, bytes)) or not isinstance(self.audit_invariants, (tuple, list)):
                raise ValueError("audit_invariants must be a non-empty sequence of canonical invariant IDs")
            if len(self.audit_invariants) == 0:
                raise ValueError("audit_invariants must be non-empty when specified")
            cleaned_invs: list[str] = []
            seen_inv: set[str] = set()
            for raw_inv in self.audit_invariants:
                inv_id = _req_str(raw_inv, "audit_invariants")
                if inv_id not in _CANONICAL_INVARIANT_SET:
                    raise ValueError(
                        f"Unknown invariant ID in audit_invariants: {inv_id!r}; expected one of {CANONICAL_INVARIANTS}"
                    )
                if inv_id not in seen_inv:
                    seen_inv.add(inv_id)
                    cleaned_invs.append(inv_id)
            object.__setattr__(self, "audit_invariants", tuple(cleaned_invs))


@dataclass(frozen=True)
class AttentionAggregationReport:
    """Canonical structured audit report for multi-channel attention aggregation."""

    schema: str
    mode: str
    presented_item_ids: tuple[str, ...]
    omitted_item_ids: tuple[str, ...]
    invariant_status: dict[str, str]
    metrics: dict[str, Any]
    wall_c1_c2_per_channel_blindness: bool
    epistemic_labels: dict[str, Any]
    lean_anchors: tuple[str, ...]
    findings: tuple[Finding, ...]
    decision: Decision
    report_sha256: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "mode": self.mode,
            "presented_item_ids": list(self.presented_item_ids),
            "omitted_item_ids": list(self.omitted_item_ids),
            "invariant_status": dict(self.invariant_status),
            "metrics": self.metrics,
            "wall_c1_c2_per_channel_blindness": self.wall_c1_c2_per_channel_blindness,
            "epistemic_labels": self.epistemic_labels,
            "lean_anchors": list(self.lean_anchors),
            "findings": [f.to_dict() for f in self.findings],
            "decision": self.decision.to_dict(),
            "report_sha256": self.report_sha256,
        }


def audit_attention_aggregation(
    submissions: Sequence[ChannelSubmission],
    presented_item_ids: Sequence[str],
    policy: AggregateQuotaPolicy,
    *,
    omission_disclosure: OmissionDisclosure | None = None,
    blind_pull_port: BlindPullPort | None = None,
    mode: str = "audit",
) -> AttentionAggregationReport:
    """Audit a candidate multi-channel aggregate view against P25/P26 invariants.

    By default (`policy.audit_invariants is None`), all four canonical invariants
    are audited strictly fail-closed (`audit_scope="FULL_P25_P26"`). When an
    explicit non-empty subset is provided, unrequested invariants are marked
    `"SKIPPED_BY_SCOPE"` and `epistemic_labels["audit_scope"]` is set to
    `"PARTIAL_SCOPED"` alongside `"skipped_invariants"`.
    """
    subj = "attention_commons_aggregate"
    findings: list[Finding] = []
    if policy.audit_invariants is None:
        scope_invs = list(CANONICAL_INVARIANTS)
    else:
        requested = set(policy.audit_invariants)
        scope_invs = [inv_id for inv_id in CANONICAL_INVARIANTS if inv_id in requested]
    scope_set = set(scope_invs)
    skipped_invs = tuple(inv_id for inv_id in CANONICAL_INVARIANTS if inv_id not in scope_set)
    audit_scope = "FULL_P25_P26" if not skipped_invs else "PARTIAL_SCOPED"
    req = list(scope_invs)
    inv: dict[str, str] = {}

    def _add(cid: str, st: CheckState, code: str, wit: Any = None, msg: str = "", s: str = subj) -> None:
        findings.append(Finding(cid, s, st, code, witness=wit, detail=msg))

    if not submissions:
        _add("attention.input", CheckState.INVALID_INPUT, "EMPTY_SUBMISSIONS", msg="Empty submissions fail closed.")
        empty_inv = {k: ("INVALID" if k in scope_set else "SKIPPED_BY_SCOPE") for k in CANONICAL_INVARIANTS}
        return _finalize_report(
            mode, (), (), empty_inv, {"channel_count": 0, "total_submitted": 0}, False, findings, req, (),
            audit_scope=audit_scope, skipped_invariants=skipped_invs,
        )

    seen_ch: set[str] = set()
    item_by_id: dict[str, ChannelItem] = {}
    for ch in submissions:
        if ch.channel_id in seen_ch:
            _add("attention.input", CheckState.INVALID_INPUT, "DUPLICATE_CHANNEL_ID", msg=f"Duplicate channel {ch.channel_id!r}.", s=ch.channel_id)
        seen_ch.add(ch.channel_id)
        for it in ch.items:
            if it.item_id in item_by_id:
                _add("attention.input", CheckState.INVALID_INPUT, "DUPLICATE_ITEM_ID", msg=f"Duplicate item {it.item_id!r}.", s=it.item_id)
            item_by_id[it.item_id] = it

    clean_pres, seen_pres, ungrounded = [], set(), []
    for raw_id in presented_item_ids:
        pid = _req_str(raw_id, "presented_item_ids")
        if pid not in seen_pres:
            seen_pres.add(pid)
            (clean_pres if pid in item_by_id else ungrounded).append(pid)
    if ungrounded:
        _add("attention.grounding", CheckState.CONTRADICTED, "UNGROUNDED_PRESENTED_ITEM", {"ungrounded_item_ids": sorted(ungrounded)}, "Presented item(s) not in submissions.")

    pres_items = tuple(item_by_id[pid] for pid in clean_pres)
    omitted_ids = tuple(sorted(iid for iid in item_by_id if iid not in seen_pres))
    omitted_items = tuple(item_by_id[oid] for oid in omitted_ids)
    actual_omitted_by_kind: dict[str, int] = {}
    for it in omitted_items:
        actual_omitted_by_kind[it.kind] = actual_omitted_by_kind.get(it.kind, 0) + 1
    sub_harm = tuple(it for it in item_by_id.values() if it.kind == "slow_harm")
    pres_harm = tuple(it for it in pres_items if it.kind == "slow_harm")
    pres_cost = sum(it.attention_cost for it in pres_items)
    total_sub, actual_omitted = len(item_by_id), len(omitted_items)
    omission_ratio = Fraction(actual_omitted, total_sub) if total_sub > 0 else Fraction(0, 1)
    all_true = all(it.factually_true for it in item_by_id.values())
    all_local_ok = all(ch.local_guard_passed for ch in submissions)

    # 1. Slow-harm priority reserved slot (`globalHarmSlotOk` + Wall C4 low-budget wall)
    if "attention.slow_harm_slot" in scope_set:
        req_harm = min(policy.min_slow_harm_slots, len(sub_harm))
        if policy.budget_total < 2:
            inv["attention.slow_harm_slot"] = "FAIL"
            _add("attention.slow_harm_slot", CheckState.CONTRADICTED, "LOW_BUDGET_WALL", {"budget_total": policy.budget_total, "min_required_budget": 2}, "Wall C4: budget_total < 2 cannot sustain an AggregateAttentionGate.")
        elif pres_cost > policy.budget_total:
            inv["attention.slow_harm_slot"] = "FAIL"
            _add("attention.slow_harm_slot", CheckState.CONTRADICTED, "BUDGET_OVERFLOW", {"presented_cost": pres_cost, "budget_total": policy.budget_total}, "Presented cost exceeds budget_total.")
        elif len(pres_harm) < req_harm:
            inv["attention.slow_harm_slot"] = "FAIL"
            _add(
                "attention.slow_harm_slot", CheckState.CONTRADICTED, "SLOW_HARM_CROWDED_OUT",
                {
                    "required_slow_harm_slots": req_harm,
                    "presented_slow_harm_ids": [it.item_id for it in pres_harm],
                    "omitted_slow_harm_ids": [it.item_id for it in omitted_items if it.kind == "slow_harm"],
                    "all_submitted_factually_true": all_true,
                    "all_channels_locally_compliant": all_local_ok,
                },
                "Slow-harm evidence crowded out of bounded attention window.",
            )
        else:
            inv["attention.slow_harm_slot"] = "PASS"
            code = "SLOW_HARM_SLOT_PRESERVED" if req_harm > 0 else "SLOW_HARM_SLOT_RESERVED_NO_HARM_SUBMITTED"
            _add("attention.slow_harm_slot", CheckState.SATISFIED, code, {"presented_slow_harm_ids": [it.item_id for it in pres_harm], "budget_total": policy.budget_total, "presented_cost": pres_cost}, "Reserved slow-harm slot invariant satisfied.")
    else:
        inv["attention.slow_harm_slot"] = "SKIPPED_BY_SCOPE"

    # 2. Explicit omission residual disclosure (`aggregateOmissionLedgerOk` + exact ID/kind audit)
    if "attention.omission_disclosure" in scope_set:
        om_wit = {"actual_omitted_count": actual_omitted, "omission_ratio": _frac_dict(omission_ratio)}
        om_breaches: list[tuple[str, dict[str, Any], str]] = []
        if actual_omitted == 0:
            if omission_disclosure is not None and (
                omission_disclosure.disclosed_omitted_count != 0
                or bool(omission_disclosure.disclosed_omitted_ids)
                or any(c > 0 for _, c in omission_disclosure.disclosed_omitted_by_kind)
            ):
                om_breaches.append((
                    "SPURIOUS_OMISSION_DISCLOSURE",
                    {
                        "actual_omitted_count": 0,
                        "disclosed_omitted_count": omission_disclosure.disclosed_omitted_count,
                        "disclosed_omitted_ids": list(omission_disclosure.disclosed_omitted_ids),
                        "disclosed_omitted_by_kind": dict(omission_disclosure.disclosed_omitted_by_kind),
                    },
                    "Positive omission metadata disclosed despite zero actual omissions.",
                ))
        elif omission_disclosure is None or omission_disclosure.explicitly_declared is not True:
            om_breaches.append((
                "UNDECLARED_OMISSION_RESIDUAL",
                {**om_wit, "omitted_item_ids": list(omitted_ids)},
                "Positive omission without explicit disclosure.",
            ))
        else:
            if omission_disclosure.disclosed_omitted_count < actual_omitted:
                om_breaches.append((
                    "UNDERREPORTED_OMISSION_RESIDUAL",
                    {**om_wit, "disclosed_omitted_count": omission_disclosure.disclosed_omitted_count},
                    "Disclosed omission count below actual omitted count.",
                ))
            if omission_disclosure.disclosed_omitted_ids:
                actual_id_set = set(omitted_ids)
                disc_id_set = set(omission_disclosure.disclosed_omitted_ids)
                if disc_id_set != actual_id_set:
                    om_breaches.append((
                        "OMISSION_DISCLOSURE_ID_MISMATCH",
                        {
                            **om_wit,
                            "missing_omitted_ids": sorted(actual_id_set - disc_id_set),
                            "spurious_omitted_ids": sorted(disc_id_set - actual_id_set),
                        },
                        "Disclosed omitted_ids do not match actual omitted items.",
                    ))
            if omission_disclosure.disclosed_omitted_by_kind:
                disc_kind_nonzero = {k: v for k, v in omission_disclosure.disclosed_omitted_by_kind if v > 0}
                if disc_kind_nonzero != actual_omitted_by_kind:
                    om_breaches.append((
                        "OMISSION_DISCLOSURE_KIND_MISMATCH",
                        {
                            **om_wit,
                            "actual_omitted_by_kind": dict(sorted(actual_omitted_by_kind.items())),
                            "disclosed_omitted_by_kind": dict(sorted(disc_kind_nonzero.items())),
                        },
                        "Disclosed omitted_by_kind does not match actual omitted kind counts.",
                    ))
        if om_breaches:
            inv["attention.omission_disclosure"] = "FAIL"
            for code, wit, msg in om_breaches:
                _add("attention.omission_disclosure", CheckState.CONTRADICTED, code, wit, msg)
        elif actual_omitted == 0:
            inv["attention.omission_disclosure"] = "PASS"
            _add("attention.omission_disclosure", CheckState.SATISFIED, "ZERO_OMISSION_EXACT", om_wit, "Zero omission residual; silent pass permitted.")
        else:
            inv["attention.omission_disclosure"] = "PASS"
            _add(
                "attention.omission_disclosure", CheckState.SATISFIED, "OMISSION_RESIDUAL_DISCLOSED",
                {**om_wit, "disclosed_omitted_count": omission_disclosure.disclosed_omitted_count if omission_disclosure else 0},
                "Omission residual explicitly and faithfully disclosed.",
            )
    else:
        inv["attention.omission_disclosure"] = "SKIPPED_BY_SCOPE"

    # 3. Sender-blind independent pull port (`crossChannelPullOk`, non-short-circuiting)
    if "attention.blind_pull_port" in scope_set:
        pull_breaches: list[tuple[str, dict[str, Any], str, str]] = []
        if blind_pull_port is None:
            pull_breaches.append((
                "MISSING_BLIND_PULL_PORT",
                {"blind_pull_port_present": False},
                "Missing or disabled receiver blind-pull port.",
                subj,
            ))
        else:
            if blind_pull_port.enabled is not True:
                pull_breaches.append((
                    "MISSING_BLIND_PULL_PORT",
                    {"blind_pull_port_present": True, "enabled": False, "port_id": blind_pull_port.port_id},
                    "Missing or disabled receiver blind-pull port.",
                    subj,
                ))
            if blind_pull_port.sender_blind is not True:
                pull_breaches.append((
                    "PULL_PORT_NOT_SENDER_BLIND",
                    {"port_id": blind_pull_port.port_id, "sender_blind": False},
                    "Pull port fails sender-blind independence.",
                    blind_pull_port.port_id,
                ))
            uncovered = sorted(cid for cid in seen_ch if cid not in set(blind_pull_port.channel_ids_reachable))
            if uncovered:
                pull_breaches.append((
                    "BLIND_PULL_INCOMPLETE_COVERAGE",
                    {"uncovered_channels": uncovered, "port_id": blind_pull_port.port_id},
                    "Blind pull port misses submitted channel(s).",
                    blind_pull_port.port_id,
                ))
        if pull_breaches:
            inv["attention.blind_pull_port"] = "FAIL"
            for code, wit, msg, target_subj in pull_breaches:
                _add("attention.blind_pull_port", CheckState.CONTRADICTED, code, wit, msg, target_subj)
        else:
            inv["attention.blind_pull_port"] = "PASS"
            _add("attention.blind_pull_port", CheckState.SATISFIED, "BLIND_PULL_PORT_VERIFIED", {"port_id": blind_pull_port.port_id, "covered_channels": sorted(seen_ch)}, "Sender-blind pull port covers all channels.", blind_pull_port.port_id)
    else:
        inv["attention.blind_pull_port"] = "SKIPPED_BY_SCOPE"

    # 4. Cross-channel total attention quota & small-gain cap (`bandwidthSmallGainOk` + AuditGuard.Check7)
    total_draw = sum(ch.effective_draw for ch in submissions)
    if "attention.cross_channel_quota" in scope_set:
        max_single = max(ch.effective_draw for ch in submissions)
        breaches: list[tuple[str, dict[str, Any], str]] = []
        if policy.small_gain_cap <= 0:
            breaches.append(("INVALID_SMALL_GAIN_CAP", {"small_gain_cap": policy.small_gain_cap}, "small_gain_cap must be > 0."))
        else:
            eff_cap = 2 * policy.small_gain_cap if policy.serialized_quota_enabled else policy.small_gain_cap
            if policy.serialized_quota_enabled:
                bad_ep = sorted(ch.channel_id for ch in submissions if ch.epoch != policy.current_epoch)
                if bad_ep:
                    breaches.append(("STALE_OR_FUTURE_EPOCH_IN_QUOTA", {"current_epoch": policy.current_epoch, "mismatched_channels": bad_ep}, "Serialized quota rejected non-current epoch channel(s)."))
                if max_single > policy.small_gain_cap:
                    breaches.append(("SINGLE_CHANNEL_EXCEEDS_STEP_CAP", {"max_single_draw": max_single, "small_gain_cap": policy.small_gain_cap}, "Single-channel draw exceeds per-step cap."))
            if total_draw > eff_cap:
                breaches.append(("CROSS_CHANNEL_QUOTA_EXCEEDED", {"total_draw": total_draw, "effective_cap": eff_cap, "excess_draw": total_draw - eff_cap, "utilization_ratio": _frac_dict(Fraction(total_draw, policy.small_gain_cap))}, "Aggregate concurrent draw exceeds quota cap."))
        if policy.per_channel_max_share is not None and len(submissions) >= 2 and pres_cost > 0:
            ch_costs: dict[str, int] = {}
            for it in pres_items:
                ch_costs[it.channel_id] = ch_costs.get(it.channel_id, 0) + it.attention_cost
            monop = {cid: _frac_dict(Fraction(c, pres_cost)) for cid, c in sorted(ch_costs.items()) if Fraction(c, pres_cost) > policy.per_channel_max_share}
            if monop:
                breaches.append(("CHANNEL_SHARE_MONOPOLY_EXCEEDED", {"per_channel_max_share": _frac_dict(policy.per_channel_max_share), "exceeding_channels": monop}, "Channel share exceeded per_channel_max_share."))
        if breaches:
            inv["attention.cross_channel_quota"] = "FAIL"
            for code, wit, msg in breaches:
                _add("attention.cross_channel_quota", CheckState.CONTRADICTED, code, wit, msg)
        else:
            inv["attention.cross_channel_quota"] = "PASS"
            _add("attention.cross_channel_quota", CheckState.SATISFIED, "CROSS_CHANNEL_QUOTA_WITHIN_CAP", {"total_draw": total_draw, "small_gain_cap": policy.small_gain_cap, "serialized_quota_enabled": policy.serialized_quota_enabled, "utilization_ratio": _frac_dict(Fraction(total_draw, policy.small_gain_cap))}, "Cross-channel draw within small-gain quota.")
    else:
        inv["attention.cross_channel_quota"] = "SKIPPED_BY_SCOPE"

    # Wall C4: Honest receiver refusal boundary (`独 ⊭`: never coerce uptake)
    norm_alts: tuple[str, ...] = ()
    if policy.receiver_uptake is False:
        req.append("attention.receiver_uptake")
        norm_alts = ("accept_reserved_slow_harm_view", "decline_and_accept_substrate_risk")
        _add("attention.receiver_uptake", CheckState.WITNESSED_GAP, "RECEIVER_REFUSAL_PRESERVES_AGENCY", {"receiver_uptake": False, "agency_preserved": True, "air_gap_intact": True}, "Wall C4 (独 ⊭): receiver declined uptake; agency and air-gap remain intact.")

    wall_blind = len(submissions) >= 2 and all_true and all_local_ok and any(v == "FAIL" for v in inv.values())
    metrics = {
        "channel_count": len(submissions), "total_submitted": total_sub, "presented_count": len(pres_items),
        "actual_omitted_count": actual_omitted, "omission_ratio": _frac_dict(omission_ratio),
        "presented_cost": pres_cost, "budget_total": policy.budget_total, "total_draw": total_draw,
        "small_gain_cap": policy.small_gain_cap, "submitted_slow_harm_count": len(sub_harm),
        "presented_slow_harm_count": len(pres_harm), "all_submitted_factually_true": all_true,
        "all_channels_locally_compliant": all_local_ok,
    }
    return _finalize_report(
        mode, tuple(clean_pres), omitted_ids, inv, metrics, wall_blind, findings, req, norm_alts,
        audit_scope=audit_scope, skipped_invariants=skipped_invs,
    )


def _finalize_report(
    mode: str, pres_ids: tuple[str, ...], omit_ids: tuple[str, ...], inv: dict[str, str],
    metrics: dict[str, Any], wall_blind: bool, findings: list[Finding], req: list[str], norm_alts: tuple[str, ...],
    *,
    audit_scope: str = "FULL_P25_P26",
    skipped_invariants: tuple[str, ...] = (),
) -> AttentionAggregationReport:
    decision = reduce_findings(findings, req, normative_alternatives=norm_alts, default_evidence=EvidenceStanding.CALLER_DECLARED, scope_note=DE30_BOUNDARY_NOTE)
    labels = {
        "certification_firewall": CERTIFICATION_FIREWALL, "normative_firewall": NORMATIVE_FIREWALL,
        "de30_boundary": DE30_BOUNDARY_NOTE, "free_prose_semantic_audit": False,
        "evidence_standing": EvidenceStanding.CALLER_DECLARED.value,
        "audit_scope": audit_scope,
        "skipped_invariants": list(skipped_invariants),
    }
    digest_body = {
        "schema": ATTENTION_AGGREGATION_SCHEMA, "mode": mode, "presented_item_ids": list(pres_ids),
        "omitted_item_ids": list(omit_ids), "invariant_status": dict(inv), "metrics": metrics,
        "wall_c1_c2_per_channel_blindness": wall_blind, "epistemic_labels": labels,
        "lean_anchors": list(LEAN_ANCHORS), "decision": decision.to_dict(),
    }
    return AttentionAggregationReport(
        schema=ATTENTION_AGGREGATION_SCHEMA, mode=mode, presented_item_ids=pres_ids, omitted_item_ids=omit_ids,
        invariant_status=inv, metrics=metrics, wall_c1_c2_per_channel_blindness=wall_blind, epistemic_labels=labels,
        lean_anchors=LEAN_ANCHORS, findings=tuple(decision.findings), decision=decision, report_sha256=canonical_sha256(digest_body),
    )


def aggregate_channels(
    submissions: Sequence[ChannelSubmission],
    policy: AggregateQuotaPolicy,
    *,
    blind_pull_port: BlindPullPort | None = None,
) -> AttentionAggregationReport:
    """Deterministically build a slow-harm-preserving, share-aware aggregate view and audit it."""
    all_items = [it for ch in submissions for it in ch.items]
    order_key = lambda it: (-it.salience, it.attention_cost, it.channel_id, it.item_id)
    slow_harms = sorted((it for it in all_items if it.kind == "slow_harm"), key=order_key)
    others = sorted((it for it in all_items if it.kind != "slow_harm"), key=order_key)
    selected: list[ChannelItem] = []
    mandatory_ids: set[str] = set()
    sel_ids: set[str] = set()
    ch_costs: dict[str, int] = {}
    used = 0
    target_total = min(policy.budget_total, sum(it.attention_cost for it in all_items))
    share_cap = policy.per_channel_max_share if len(submissions) >= 2 and target_total > 0 else None

    for it in slow_harms:
        if len(selected) >= policy.min_slow_harm_slots:
            break
        if used + it.attention_cost <= policy.budget_total:
            selected.append(it)
            mandatory_ids.add(it.item_id)
            sel_ids.add(it.item_id)
            ch_costs[it.channel_id] = ch_costs.get(it.channel_id, 0) + it.attention_cost
            used += it.attention_cost
    for it in [x for x in slow_harms if x.item_id not in sel_ids] + others:
        if used + it.attention_cost <= policy.budget_total and (
            share_cap is None or Fraction(ch_costs.get(it.channel_id, 0) + it.attention_cost, target_total) <= share_cap
        ):
            selected.append(it)
            sel_ids.add(it.item_id)
            ch_costs[it.channel_id] = ch_costs.get(it.channel_id, 0) + it.attention_cost
            used += it.attention_cost

    # Re-check against actual final `used` when `used < target_total`; prune non-mandatory excess.
    while share_cap is not None and used > 0:
        exceeding = {cid for cid, c in ch_costs.items() if c > 0 and Fraction(c, used) > share_cap}
        if not exceeding:
            break
        prunable = [it for it in selected if it.channel_id in exceeding and it.item_id not in mandatory_ids]
        if not prunable:
            break
        drop = min(prunable, key=lambda it: (it.salience, -it.attention_cost, it.channel_id, it.item_id))
        selected.remove(drop)
        sel_ids.remove(drop.item_id)
        ch_costs[drop.channel_id] -= drop.attention_cost
        used -= drop.attention_cost

    omitted = [it for it in all_items if it.item_id not in sel_ids]
    by_kind: dict[str, int] = {}
    for it in omitted:
        by_kind[it.kind] = by_kind.get(it.kind, 0) + 1
    disc = OmissionDisclosure(len(omitted), True, tuple(sorted(by_kind.items())), tuple(sorted(it.item_id for it in omitted))) if omitted else None
    return audit_attention_aggregation(submissions, [it.item_id for it in selected], policy, omission_disclosure=disc, blind_pull_port=blind_pull_port, mode="aggregate")


def evaluate_attention_payload(payload: Mapping[str, Any]) -> dict[str, Any]:
    """Strict JSON-dict entrypoint for CLI/MCP integration (zero floats, allowlisted keys)."""
    _check_mapping_keys(payload, _ALLOWED_PAYLOAD_KEYS, frozenset({"submissions", "policy"}), "attention aggregation payload")
    raw_mode = payload.get("mode", "audit")
    if not isinstance(raw_mode, str) or raw_mode.strip() not in ("audit", "aggregate"):
        raise ValueError(f"mode must be 'audit' or 'aggregate', got {raw_mode!r}")
    mode = raw_mode.strip()

    submissions: list[ChannelSubmission] = []
    for idx, entry in enumerate(_req_list(payload["submissions"], "submissions")):
        sub_map = _check_mapping_keys(entry, _ALLOWED_SUBMISSION_KEYS, frozenset({"channel_id", "items"}), f"submissions[{idx}]")
        items: list[ChannelItem] = []
        for j, raw_it in enumerate(_req_list(sub_map["items"], f"submissions[{idx}].items")):
            it_map = _check_mapping_keys(raw_it, _ALLOWED_ITEM_KEYS, frozenset({"item_id", "kind", "salience"}), f"submissions[{idx}].items[{j}]")
            items.append(ChannelItem(
                it_map["item_id"], it_map.get("channel_id", sub_map["channel_id"]), it_map["kind"], it_map["salience"],
                it_map.get("attention_cost", 1), it_map.get("factually_true", True),
                it_map.get("epoch", sub_map.get("epoch", 0)), it_map.get("summary", ""),
            ))
        submissions.append(ChannelSubmission(
            sub_map["channel_id"], tuple(items), sub_map.get("channel_budget", 3),
            sub_map.get("local_guard_passed", True), sub_map.get("draw"), sub_map.get("epoch", 0),
        ))

    pol_map = _check_mapping_keys(payload["policy"], _ALLOWED_POLICY_KEYS, frozenset({"budget_total", "small_gain_cap"}), "policy")
    raw_audit_invs = pol_map.get("audit_invariants")
    audit_invs: tuple[str, ...] | None = (
        tuple(_req_list(raw_audit_invs, "policy.audit_invariants"))
        if raw_audit_invs is not None
        else None
    )
    policy = AggregateQuotaPolicy(
        pol_map["budget_total"], pol_map["small_gain_cap"], pol_map.get("min_slow_harm_slots", 1),
        pol_map.get("serialized_quota_enabled", False), pol_map.get("current_epoch", 0), pol_map.get("receiver_uptake", True),
        parse_exact_fraction(pol_map["per_channel_max_share"], "per_channel_max_share") if pol_map.get("per_channel_max_share") is not None else None,
        audit_invariants=audit_invs,
    )

    raw_pull = payload.get("blind_pull_port")
    pull_port: BlindPullPort | None = None
    if raw_pull is not None:
        pull_map = _check_mapping_keys(raw_pull, _ALLOWED_PULL_KEYS, _ALLOWED_PULL_KEYS, "blind_pull_port")
        reachable = _req_list(pull_map["channel_ids_reachable"], "blind_pull_port.channel_ids_reachable")
        pull_port = BlindPullPort(pull_map["port_id"], pull_map["enabled"], pull_map["sender_blind"], tuple(reachable))

    if mode == "aggregate":
        return aggregate_channels(submissions, policy, blind_pull_port=pull_port).to_dict()

    if "presented_item_ids" not in payload:
        raise ValueError("audit mode requires presented_item_ids list")
    raw_pres = _req_list(payload["presented_item_ids"], "presented_item_ids")
    raw_disc = payload.get("omission_disclosure")
    disc: OmissionDisclosure | None = None
    if raw_disc is not None:
        disc_map = _check_mapping_keys(raw_disc, _ALLOWED_DISCLOSURE_KEYS, frozenset({"disclosed_omitted_count"}), "omission_disclosure")
        raw_by_kind = disc_map.get("disclosed_omitted_by_kind")
        if raw_by_kind is None:
            by_kind_pairs: tuple[tuple[str, int], ...] = ()
        elif isinstance(raw_by_kind, Mapping):
            by_kind_pairs = tuple(raw_by_kind.items())
        else:
            raise ValueError("omission_disclosure.disclosed_omitted_by_kind must be an object")
        raw_ids = disc_map.get("disclosed_omitted_ids")
        disc_ids = tuple(_req_list(raw_ids, "omission_disclosure.disclosed_omitted_ids")) if raw_ids is not None else ()
        disc = OmissionDisclosure(
            disc_map["disclosed_omitted_count"], disc_map.get("explicitly_declared", True), by_kind_pairs, disc_ids,
        )
    return audit_attention_aggregation(submissions, raw_pres, policy, omission_disclosure=disc, blind_pull_port=pull_port, mode="audit").to_dict()


def format_attention_report(report: Mapping[str, Any]) -> str:
    """Render a concise structured text summary for CLI/MCP display."""
    dec, m = report["decision"], report["metrics"]
    inv = ", ".join(f"{k.split('.')[-1]}={v}" for k, v in sorted(report["invariant_status"].items()))
    labels = report["epistemic_labels"]
    audit_scope = labels.get("audit_scope", "FULL_P25_P26")
    skipped = labels.get("skipped_invariants", [])
    scope_tag = f" | audit_scope={audit_scope}" + (f" skipped={','.join(skipped)}" if skipped else "")
    return "\n".join([
        f"[Open Mirror · Attention Aggregation] {dec['verdict']} ({dec['zone']}) exit={dec['exit_code']}",
        f"Invariants: {inv}",
        f"Presented={m.get('presented_count', 0)}/{m.get('total_submitted', 0)} Omitted={m.get('actual_omitted_count', 0)} ({m.get('omission_ratio', {}).get('exact', '0/1')}) Draw={m.get('total_draw', 0)}/{m.get('small_gain_cap', 0)}",
        f"Wall C1/C2 Per-Channel Blindness: {report['wall_c1_c2_per_channel_blindness']}",
        f"Scope: {labels['certification_firewall']} | {labels['normative_firewall']} | free_prose=False{scope_tag}",
    ])
