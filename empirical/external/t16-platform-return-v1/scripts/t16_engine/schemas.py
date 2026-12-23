"""Canonical zero-float immutable schemas and graph primitives for T16-PLATFORM-RETURN-V1.

Pure Python 3.11+ standard library only (`PATH=""` and `python3 -B -O` safe):
- ZERO bare `assert` statements
- ZERO floating-point literals or `float()` calls
- Strict JSON decoding (`parse_float=_reject_float_constant`,
  `parse_constant=_reject_float_constant`, matching `mirror/empirical_status.py#L472`)
- Exact `WriteClosure` / `AirGapCut` graph duality matching
  `Dao.Core.Structure.DynamicWriteGraph#L80-L106` (`shielded_max = V \\ W_cl`
  and `upstream_cone`).
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from datetime import datetime
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence


EVENT_DAG_SCHEMA = "t16-event-dag/v1"
RECOURSE_GRAPH_SCHEMA = "t16-recourse-graph/v1"
METRIC_FILTER_SCHEMA = "t16-metric-filter/v1"

DISCOVERY_MANIFEST_SCHEMA = "t16-discovery-manifest/v1"
DISCOVERY_CASE_SCHEMA = "t16-discovery-case/v1"
STAGE1_EVENTS_INDEX_SCHEMA = "t16-stage1-events-index/v1"
STAGE1_CODER_SCHEMA = "t16-stage1-coder-exante/v1"
STAGE1_DUAL_AUDIT_SCHEMA = "t16-stage1-dual-coding-audit/v1"
SAMPLING_ATTRITION_SCHEMA = "t16-sampling-attrition-log/v1"
STAGE2_OUTCOMES_SCHEMA = "t16-stage2-outcomes/v1"

MISSING_TOKEN = "MISSING_UNREPORTED"
CONTAMINATION_ERROR_CODE = "CONTAMINATION_ERROR"

VALID_STRATA: frozenset[str] = frozenset({"S1", "S2", "S3"})
VALID_LAYERS: frozenset[str] = frozenset({"DISCOVERY_CALIBRATION", "HELDOUT_VALIDATION"})
VALID_STAGES: frozenset[str] = frozenset({"STAGE1_EXANTE", "STAGE2_OUTCOME"})
VALID_TRIGGERS: frozenset[str] = frozenset({"TRIG-1", "TRIG-2", "TRIG-3", "TRIG-4", "TRIG-5"})
VALID_FAMILIARITY: frozenset[str] = frozenset({"NONE", "PARTIAL", "FULL"})
VALID_RETURN_DIRS: frozenset[int] = frozenset({-1, 0, 1})
VALID_NODE_ROLES: frozenset[str] = frozenset(
    {"POLICY_CTRL", "FEEDBACK_CH", "EXPORT_API", "ALT_RUNTIME", "DIST_RAIL", "GOVERNANCE"}
)
VALID_EDGE_KINDS: frozenset[str] = frozenset(
    {"WRITE_INFLUENCE", "RUNTIME_DEP", "DIST_ACCESS", "LEGAL_CONSTRAINT"}
)
VALID_DAG_EDGE_KINDS: frozenset[str] = frozenset({"SUPERSEDES", "FOLLOWUP_RULE", "FORK_SPAWN"})
VALID_C4_TAGS: frozenset[str] = frozenset(
    {
        "OFFICIAL_CITES_USER_OR_DEV_EXIT",
        "OFFICIAL_CITES_FORK_OR_MIGRATION",
        "SEC_FILING_CHURN_RISK_DISCLOSURE",
        "BINDING_REGULATORY_OR_COURT_ORDER",
        "UNMAPPED_YET_INTERNAL_BLACKBOX",
    }
)

BLOCK_B_PRIMITIVE_KEYS: tuple[str, ...] = (
    "B1a_no_open_bulk_export",
    "B1b_workflow_contract_lock",
    "B2a_has_runnable_alt",
    "B2b_irrevocable_open_spec",
    "B2c_independent_dist_rail",
    "B3a_institutional_recourse",
)

_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_FRAC_RE = re.compile(r"^-?[0-9]+(?:/[1-9][0-9]*)?$")
_READ_CHUNK = 65536


class SchemaError(ValueError):
    """Raised when an input artifact violates T1-16 strict schema or zero-float rules."""


class ContaminationError(RuntimeError):
    """Raised when Layer 2 held-out data intersects Layer 1 Discovery quarantine."""


def _reject_float_constant(raw: str) -> Any:
    raise SchemaError(
        f"floating-point or non-finite JSON literal forbidden in T1-16 data: {raw!r}"
    )


def loads_strict_json(raw_text: str) -> Any:
    """Decode JSON strictly forbidding all floating-point and non-finite literals."""
    try:
        return json.loads(
            raw_text,
            parse_float=_reject_float_constant,
            parse_constant=_reject_float_constant,
        )
    except SchemaError:
        raise
    except Exception as exc:
        raise SchemaError(f"invalid JSON payload: {exc}") from exc


def load_strict_json_file(path: Path) -> Any:
    """Read UTF-8 JSON file using strict zero-float decoding."""
    if not path.is_file():
        raise SchemaError(f"required JSON file missing: {path}")
    return loads_strict_json(path.read_text(encoding="utf-8"))


def canonical_json_dumps(obj: Any) -> str:
    """Deterministic sorted-key UTF-8 JSON serializer (rejecting floats if present)."""
    _assert_no_floats(obj, "$")
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False) + "\n"


def _assert_no_floats(val: Any, loc: str) -> None:
    if isinstance(val, float):
        raise SchemaError(f"float object forbidden at {loc}: {val!r}")
    if isinstance(val, dict):
        for k, v in val.items():
            _assert_no_floats(v, f"{loc}.{k}")
    elif isinstance(val, (list, tuple)):
        for idx, item in enumerate(val):
            _assert_no_floats(item, f"{loc}[{idx}]")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(_READ_CHUNK)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def is_sha256_hex(val: Any) -> bool:
    return isinstance(val, str) and bool(_SHA256_RE.fullmatch(val))


def parse_strict_int(val: Any, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise SchemaError(f"{name} must be an integer (not bool/float), got {val!r}")
    return val


def parse_strict_bit(val: Any, name: str) -> int:
    ival = parse_strict_int(val, name)
    if ival not in (0, 1):
        raise SchemaError(f"{name} must be 0 or 1, got {ival!r}")
    return ival


def parse_fraction(val: Any, name: str = "value") -> Fraction:
    """Parse exact rational from `int`, `Fraction`, or canonical `'p/q'` / `'p'` string."""
    if isinstance(val, Fraction):
        return val
    if isinstance(val, bool) or isinstance(val, float):
        raise SchemaError(f"{name} must be exact rational string or int, got {val!r}")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if not _FRAC_RE.fullmatch(s):
            raise SchemaError(
                f"{name} must match canonical rational 'p/q' or 'p' (positive den), got {val!r}"
            )
        if "/" in s:
            num_s, den_s = s.split("/", 1)
            return Fraction(int(num_s), int(den_s))
        return Fraction(int(s), 1)
    raise SchemaError(f"{name} unsupported rational type: {type(val).__name__}")


def parse_optional_fraction(val: Any, name: str = "value") -> Fraction | None:
    if val is None or val == MISSING_TOKEN:
        return None
    return parse_fraction(val, name)


def format_fraction(frac: Fraction) -> str:
    """Serialize Fraction strictly as reduced `'p/q'` string."""
    if not isinstance(frac, Fraction):
        raise SchemaError(f"expected Fraction, got {type(frac).__name__}")
    return f"{frac.numerator}/{frac.denominator}"


def parse_iso_utc(raw: Any, name: str) -> datetime:
    if not isinstance(raw, str) or not raw.strip():
        raise SchemaError(f"{name} must be a non-empty ISO-8601 UTC string, got {raw!r}")
    s = raw.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(s)
    except ValueError as exc:
        raise SchemaError(f"{name} invalid ISO-8601 timestamp {raw!r}: {exc}") from exc
    if dt.tzinfo is None:
        raise SchemaError(f"{name} must include explicit timezone (UTC), got {raw!r}")
    return dt


def compute_s_recourse(bits: Sequence[int]) -> Fraction:
    """Compute zero-parameter exact S_recourse in {0/1, 1/6, ..., 1/1} from 6 Block B bits.

    `bits` order: `(B1a, B1b, B2a, B2b, B2c, B3a)`.
    """
    if len(bits) != 6:
        raise SchemaError(f"expected 6 Block B bits, got {len(bits)}")
    b1a, b1b, b2a, b2b, b2c, b3a = (parse_strict_bit(b, f"bit[{i}]") for i, b in enumerate(bits))
    num = (1 - b1a) + (1 - b1b) + b2a + b2b + b2c + b3a
    return Fraction(num, 6)


def extract_block_b_bits(block_b: Mapping[str, Any]) -> tuple[int, int, int, int, int, int]:
    """Extract canonical 6-tuple `(B1a, B1b, B2a, B2b, B2c, B3a)` from a Block B dict."""
    vals = []
    for key in BLOCK_B_PRIMITIVE_KEYS:
        if key not in block_b:
            raise SchemaError(f"missing required Block B key: {key}")
        vals.append(parse_strict_bit(block_b[key], key))
    return (vals[0], vals[1], vals[2], vals[3], vals[4], vals[5])


@dataclass(frozen=True)
class SourceArtifact:
    artifact_id: str
    url_or_ref: str
    captured_utc: str
    event_date_utc: str
    stage: str
    sha256: str

    def __post_init__(self) -> None:
        if not isinstance(self.artifact_id, str) or not self.artifact_id:
            raise SchemaError("SourceArtifact.artifact_id must be non-empty str")
        if not isinstance(self.url_or_ref, str) or not self.url_or_ref:
            raise SchemaError("SourceArtifact.url_or_ref must be non-empty str")
        parse_iso_utc(self.captured_utc, "captured_utc")
        parse_iso_utc(self.event_date_utc, "event_date_utc")
        if self.stage not in VALID_STAGES:
            raise SchemaError(f"invalid SourceArtifact.stage: {self.stage!r}")
        if not is_sha256_hex(self.sha256):
            raise SchemaError(f"invalid SHA-256 hex: {self.sha256!r}")


@dataclass(frozen=True)
class EventNode:
    event_id: str
    entity_slug: str
    interface_cluster: str
    parent_cik_or_id: str
    domains: tuple[str, ...]
    stratum: str
    layer: str
    t0_utc: str
    trigger_id: str
    conglomerate_sensitivity: bool
    coder_prior_familiarity: str
    stage1_artifacts: tuple[SourceArtifact, ...]
    stage2_artifacts: tuple[SourceArtifact, ...] = ()

    def __post_init__(self) -> None:
        for field_name, val in (
            ("event_id", self.event_id),
            ("entity_slug", self.entity_slug),
            ("interface_cluster", self.interface_cluster),
            ("parent_cik_or_id", self.parent_cik_or_id),
        ):
            if not isinstance(val, str) or not val.strip():
                raise SchemaError(f"EventNode.{field_name} must be non-empty str")
        if self.stratum not in VALID_STRATA:
            raise SchemaError(f"invalid stratum: {self.stratum!r}")
        if self.layer not in VALID_LAYERS:
            raise SchemaError(f"invalid layer: {self.layer!r}")
        parse_iso_utc(self.t0_utc, "t0_utc")
        if self.trigger_id not in VALID_TRIGGERS:
            raise SchemaError(f"invalid trigger_id: {self.trigger_id!r}")
        if not isinstance(self.conglomerate_sensitivity, bool):
            raise SchemaError("conglomerate_sensitivity must be bool")
        if self.coder_prior_familiarity not in VALID_FAMILIARITY:
            raise SchemaError(f"invalid familiarity: {self.coder_prior_familiarity!r}")
        for art in self.stage1_artifacts:
            if art.stage != "STAGE1_EXANTE":
                raise SchemaError(f"stage1_artifacts contains non-Stage1 entry: {art.artifact_id}")
        for art in self.stage2_artifacts:
            if art.stage != "STAGE2_OUTCOME":
                raise SchemaError(f"stage2_artifacts contains non-Stage2 entry: {art.artifact_id}")


@dataclass(frozen=True)
class PlatformEventDAG:
    schema: str
    events: tuple[EventNode, ...]
    edges: tuple[tuple[str, str, str], ...]
    quarantine_slugs: frozenset[str]
    quarantine_parents: frozenset[str]
    quarantine_domains: frozenset[str]
    quarantine_sha256s: frozenset[str]

    def validate(self, require_empty_stage2: bool = False) -> None:
        if self.schema != EVENT_DAG_SCHEMA:
            raise SchemaError(f"unexpected DAG schema: {self.schema!r}")
        by_id: dict[str, EventNode] = {}
        t0_map: dict[str, datetime] = {}
        clusters: dict[tuple[str, str], list[tuple[datetime, str]]] = {}

        for ev in self.events:
            if ev.event_id in by_id:
                raise SchemaError(f"duplicate event_id: {ev.event_id}")
            by_id[ev.event_id] = ev
            dt = parse_iso_utc(ev.t0_utc, f"{ev.event_id}.t0_utc")
            t0_map[ev.event_id] = dt
            if require_empty_stage2 and ev.stage2_artifacts:
                raise SchemaError(
                    f"Stage 1 lock violation: {ev.event_id} has non-empty stage2_artifacts"
                )
            if ev.layer == "HELDOUT_VALIDATION":
                self._check_not_contaminated(ev)
                clusters.setdefault((ev.entity_slug.lower(), ev.interface_cluster.lower()), []).append(
                    (dt, ev.event_id)
                )

        # 730-day deduplication per (entity_slug, interface_cluster)
        for cluster_key, items in clusters.items():
            items.sort(key=lambda pair: pair[0])
            for idx in range(1, len(items)):
                delta_days = (items[idx][0] - items[idx - 1][0]).days
                if delta_days < 730:
                    raise SchemaError(
                        f"730-day cluster dedup violation for {cluster_key}: "
                        f"{items[idx - 1][1]} and {items[idx][1]} are {delta_days}d apart"
                    )

        # Edge validity + acyclicity (Kahn topological sort)
        indeg: dict[str, int] = {eid: 0 for eid in by_id}
        adj: dict[str, list[str]] = {eid: [] for eid in by_id}
        for src, dst, kind in self.edges:
            if src not in by_id or dst not in by_id:
                raise SchemaError(f"DAG edge references unknown event: {src} -> {dst}")
            if kind not in VALID_DAG_EDGE_KINDS:
                raise SchemaError(f"invalid DAG edge kind: {kind!r}")
            if t0_map[src] > t0_map[dst]:
                raise SchemaError(f"DAG edge reverses chronological order: {src} -> {dst}")
            adj[src].append(dst)
            indeg[dst] += 1

        q = deque(eid for eid, deg in indeg.items() if deg == 0)
        visited = 0
        while q:
            cur = q.popleft()
            visited += 1
            for nxt in adj[cur]:
                indeg[nxt] -= 1
                if indeg[nxt] == 0:
                    q.append(nxt)
        if visited != len(by_id):
            raise SchemaError("PlatformEventDAG contains a cycle")

    def _check_not_contaminated(self, ev: EventNode) -> None:
        q_slugs = {s.lower() for s in self.quarantine_slugs}
        q_parents = {p.lower() for p in self.quarantine_parents}
        q_domains = {d.lower() for d in self.quarantine_domains}
        q_hashes = {h.lower() for h in self.quarantine_sha256s}
        if ev.entity_slug.lower() in q_slugs:
            raise ContaminationError(
                f"{CONTAMINATION_ERROR_CODE}: entity_slug {ev.entity_slug!r} in Layer 1 quarantine"
            )
        if (not ev.conglomerate_sensitivity) and (ev.parent_cik_or_id.lower() in q_parents):
            raise ContaminationError(
                f"{CONTAMINATION_ERROR_CODE}: parent {ev.parent_cik_or_id!r} in Layer 1 quarantine"
            )
        for dom in ev.domains:
            if dom.lower() in q_domains:
                raise ContaminationError(
                    f"{CONTAMINATION_ERROR_CODE}: domain {dom!r} in Layer 1 quarantine"
                )
        for art in (*ev.stage1_artifacts, *ev.stage2_artifacts):
            if art.sha256.lower() in q_hashes:
                raise ContaminationError(
                    f"{CONTAMINATION_ERROR_CODE}: artifact sha256 {art.sha256} in Layer 1 quarantine"
                )


@dataclass(frozen=True)
class RecourseNode:
    node_id: str
    role: str
    revocable_by_platform: bool

    def __post_init__(self) -> None:
        if not isinstance(self.node_id, str) or not self.node_id:
            raise SchemaError("RecourseNode.node_id must be non-empty str")
        if self.role not in VALID_NODE_ROLES:
            raise SchemaError(f"invalid RecourseNode.role: {self.role!r}")
        if not isinstance(self.revocable_by_platform, bool):
            raise SchemaError("RecourseNode.revocable_by_platform must be bool")


@dataclass(frozen=True)
class RecourseEdge:
    src: str
    dst: str
    edge_kind: str
    switching_cost_num: int
    switching_cost_den: int

    def __post_init__(self) -> None:
        if not self.src or not self.dst:
            raise SchemaError("RecourseEdge endpoints must be non-empty")
        if self.edge_kind not in VALID_EDGE_KINDS:
            raise SchemaError(f"invalid edge_kind: {self.edge_kind!r}")
        num = parse_strict_int(self.switching_cost_num, "switching_cost_num")
        den = parse_strict_int(self.switching_cost_den, "switching_cost_den")
        if num < 0 or den <= 0:
            raise SchemaError(f"switching_cost must be >= 0 with den > 0, got {num}/{den}")

    @property
    def switching_cost(self) -> Fraction:
        return Fraction(self.switching_cost_num, self.switching_cost_den)


@dataclass(frozen=True)
class AirGapCutWitness:
    """Exact AirGapCut duality witness matching `DynamicWriteGraph#L80-L106`."""

    anchor: str
    has_air_gap_cut: bool
    write_closure: frozenset[str]
    shielded_max: frozenset[str]
    upstream_cone: frozenset[str]


@dataclass(frozen=True)
class CouplingRecourseGraph:
    """Strictly immutable provenance/recourse graph (optional structural auxiliary)."""

    schema: str
    nodes: tuple[RecourseNode, ...]
    edges: tuple[RecourseEdge, ...]
    policy_write_roots: frozenset[str]
    recourse_anchors: frozenset[str]
    notice_days: int

    def __post_init__(self) -> None:
        if self.schema != RECOURSE_GRAPH_SCHEMA:
            raise SchemaError(f"unexpected recourse graph schema: {self.schema!r}")
        node_ids = [n.node_id for n in self.nodes]
        if len(set(node_ids)) != len(node_ids):
            raise SchemaError("duplicate node_id in CouplingRecourseGraph")
        id_set = frozenset(node_ids)
        for edge in self.edges:
            if edge.src not in id_set or edge.dst not in id_set:
                raise SchemaError(f"edge references unknown node: {edge.src} -> {edge.dst}")
        for r in self.policy_write_roots:
            if r not in id_set:
                raise SchemaError(f"policy_write_root unknown: {r}")
        for a in self.recourse_anchors:
            if a not in id_set:
                raise SchemaError(f"recourse_anchor unknown: {a}")
        nd = parse_strict_int(self.notice_days, "notice_days")
        if nd < 0:
            raise SchemaError(f"notice_days must be >= 0, got {nd}")

    def all_node_ids(self) -> frozenset[str]:
        return frozenset(n.node_id for n in self.nodes)

    def write_closure(self) -> frozenset[str]:
        """Forward BFS over `WRITE_INFLUENCE` edges from `policy_write_roots`."""
        adj: dict[str, list[str]] = {}
        for edge in self.edges:
            if edge.edge_kind == "WRITE_INFLUENCE":
                adj.setdefault(edge.src, []).append(edge.dst)
        visited: set[str] = set(self.policy_write_roots)
        q: deque[str] = deque(sorted(self.policy_write_roots))
        while q:
            cur = q.popleft()
            for nxt in adj.get(cur, ()):
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        return frozenset(visited)

    def upstream_cone(self, anchor: str) -> frozenset[str]:
        """Backward BFS over `WRITE_INFLUENCE` edges ending at `anchor`."""
        if anchor not in self.all_node_ids():
            raise SchemaError(f"unknown anchor: {anchor!r}")
        rev: dict[str, list[str]] = {}
        for edge in self.edges:
            if edge.edge_kind == "WRITE_INFLUENCE":
                rev.setdefault(edge.dst, []).append(edge.src)
        visited: set[str] = {anchor}
        q: deque[str] = deque([anchor])
        while q:
            cur = q.popleft()
            for prev in rev.get(cur, ()):
                if prev not in visited:
                    visited.add(prev)
                    q.append(prev)
        return frozenset(visited)

    def air_gap_cut_witness(self, anchor: str) -> AirGapCutWitness:
        """Exact `AirGapCut` witness (`DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`).

        `AirGapCut` exists iff `anchor not in WriteClosure`. When it exists:
        - `shielded_max = V \\ WriteClosure` (maximal backward-closed shield),
        - `upstream_cone = {v : v ->* anchor}` (minimal backward-closed shield).
        Both satisfy `anchorIn`, `policyDisjoint`, and `backwardClosed`.
        """
        w_cl = self.write_closure()
        cone = self.upstream_cone(anchor)
        has_cut = anchor not in w_cl
        shielded_max = self.all_node_ids() - w_cl if has_cut else frozenset()
        return AirGapCutWitness(
            anchor=anchor,
            has_air_gap_cut=has_cut,
            write_closure=w_cl,
            shielded_max=shielded_max,
            upstream_cone=cone if has_cut else frozenset(),
        )

    def all_feedback_channels_captured(self) -> bool | None:
        """Return True iff at least one FEEDBACK_CH exists and ALL lie in WriteClosure."""
        fb_nodes = [n.node_id for n in self.nodes if n.role == "FEEDBACK_CH"]
        if not fb_nodes:
            return None
        w_cl = self.write_closure()
        return all(nid in w_cl for nid in fb_nodes)


@dataclass(frozen=True)
class ExactCohortCounts:
    n_pre_obj: int
    n_ret_obj: int
    n_unk_obj: int
    n_pre_non: int
    n_ret_non: int
    n_unk_non: int
    retained_healthy_num: int
    retained_total_den: int
    pre_baseline_healthy_num: int
    full_pre_healthy_num: int | None
    fast_reversal_excluded: bool
    migrated_independent_alt: int
    shifted_closed_rival: int
    ceased_activity: int
    unknown_unverified: int

    def __post_init__(self) -> None:
        ints = (
            ("n_pre_obj", self.n_pre_obj),
            ("n_ret_obj", self.n_ret_obj),
            ("n_unk_obj", self.n_unk_obj),
            ("n_pre_non", self.n_pre_non),
            ("n_ret_non", self.n_ret_non),
            ("n_unk_non", self.n_unk_non),
            ("retained_healthy_num", self.retained_healthy_num),
            ("retained_total_den", self.retained_total_den),
            ("pre_baseline_healthy_num", self.pre_baseline_healthy_num),
            ("migrated_independent_alt", self.migrated_independent_alt),
            ("shifted_closed_rival", self.shifted_closed_rival),
            ("ceased_activity", self.ceased_activity),
            ("unknown_unverified", self.unknown_unverified),
        )
        for name, val in ints:
            ival = parse_strict_int(val, name)
            if ival < 0:
                raise SchemaError(f"{name} must be >= 0, got {ival}")
        if self.n_ret_obj + self.n_unk_obj > self.n_pre_obj:
            raise SchemaError("n_ret_obj + n_unk_obj exceeds n_pre_obj")
        if self.n_ret_non + self.n_unk_non > self.n_pre_non:
            raise SchemaError("n_ret_non + n_unk_non exceeds n_pre_non")
        if self.retained_total_den != self.n_ret_obj + self.n_ret_non:
            raise SchemaError("retained_total_den must equal n_ret_obj + n_ret_non")
        if self.retained_healthy_num > self.retained_total_den:
            raise SchemaError("retained_healthy_num exceeds retained_total_den")
        n_pre_total = self.n_pre_obj + self.n_pre_non
        if self.pre_baseline_healthy_num > n_pre_total:
            raise SchemaError("pre_baseline_healthy_num exceeds n_pre_total")
        if self.full_pre_healthy_num is not None:
            fph = parse_strict_int(self.full_pre_healthy_num, "full_pre_healthy_num")
            if fph < 0 or fph > n_pre_total:
                raise SchemaError("full_pre_healthy_num out of [0, n_pre_total]")
        if not isinstance(self.fast_reversal_excluded, bool):
            raise SchemaError("fast_reversal_excluded must be bool")
        n_not_ret = n_pre_total - self.retained_total_den
        dest_sum = (
            self.migrated_independent_alt
            + self.shifted_closed_rival
            + self.ceased_activity
            + self.unknown_unverified
        )
        if dest_sum != n_not_ret:
            raise SchemaError(
                f"destination partition sum ({dest_sum}) != non-retained count ({n_not_ret})"
            )


@dataclass(frozen=True)
class MetricFilterState:
    """Strict Stage 1 (`A-Pre <= t0`) vs Stage 2 (`A-Post > t0`) state record."""

    schema: str
    event_id: str
    # Stage 1 (<= t0)
    a_pre_rev_2fy_cents: tuple[int | None, int | None]
    a_pre_op_margin_bps: int | None
    a_pre_active_users: int | None
    recourse_bits: tuple[int, int, int, int, int, int]
    b3b_internal_feedback_revocable: int
    # Stage 2 (> t0; None when frozen at Stage 1)
    a_post_prefix: tuple[tuple[Fraction | None, ...], ...] = ()
    a5_pre_bifurcation_pass: bool | None = None
    cohort: ExactCohortCounts | None = None
    outcome_return_dir: int | None = None
    outcome_recourse_delta: int | None = None
    c4_return_channel: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if self.schema != METRIC_FILTER_SCHEMA:
            raise SchemaError(f"unexpected MetricFilterState schema: {self.schema!r}")
        if not self.event_id:
            raise SchemaError("event_id must be non-empty")
        compute_s_recourse(self.recourse_bits)
        parse_strict_bit(
            self.b3b_internal_feedback_revocable, "b3b_internal_feedback_revocable"
        )
        if self.outcome_return_dir is not None and self.outcome_return_dir not in VALID_RETURN_DIRS:
            raise SchemaError(f"invalid outcome_return_dir: {self.outcome_return_dir!r}")
        if (
            self.outcome_recourse_delta is not None
            and self.outcome_recourse_delta not in VALID_RETURN_DIRS
        ):
            raise SchemaError(f"invalid outcome_recourse_delta: {self.outcome_recourse_delta!r}")
        for tag in self.c4_return_channel:
            if tag not in VALID_C4_TAGS:
                raise SchemaError(f"invalid C4 tag: {tag!r}")
