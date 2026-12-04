"""Static verifier, compiled-only execution VM, and cross-turn provenance session (`道言·契证`).

Pure Python 3.11+ stdlib (`-B -O`-safe, ZERO `assert`, ZERO raw `float`s).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import re
from typing import Any, Sequence

from .ast_schema import (
    OVERALL_CERTIFICATION,
    AnchoredRenewalRule,
    Carrier,
    ChannelKind,
    DistCross,
    DocClass,
    ExecutionTrace,
    Firewall1Guard,
    Firewall2MetaDenial,
    Firewall2PositiveEntail,
    FormalChineseDoc,
    FormalTerm,
    GradedEvidence,
    OpenFuture,
    Quot,
    RatioCmp,
    SelfReplayRule,
    walk_terms,
)


VALID_CHANNELS = frozenset(c.value for c in ChannelKind)
VALID_STRATA = frozenset({"S1", "S2", "S3"})
VALID_CMP_OPS = frozenset({"<", "<=", "=", "!=", ">=", ">"})
_OPAQUE_CARRIER_MARKERS = frozenset({"opaque", "escape_hatch", "raw_escape", "ungrounded"})

_SACRED_TERMS: tuple[str, ...] = (
    "生生",
    "止戈",
    "开源互惠",
    "开源",
    "锚定续生",
    "LiveHandle",
)

_REDEF_REGEXES: tuple[re.Pattern[str], ...] = (
    re.compile(r"\blet\s+(?:生生|止戈|开源互惠|开源|LiveHandle)\s+mean\b", re.IGNORECASE),
    re.compile(r"\bdefine\s+(?:生生|止戈|开源互惠|开源)\s+as\b", re.IGNORECASE),
    re.compile(r"\bredefine\s+(?:生生|止戈|开源互惠|开源)\b", re.IGNORECASE),
    re.compile(r"(?:令|将|把)\s*(?:生生|止戈|开源互惠|开源|锚定续生)\s*(?:定义为|意为|视作|当作)"),
)

_CIRCULAR_REGEXES: tuple[re.Pattern[str], ...] = (
    re.compile(r"reproduc\w+\s+the\s+recorded\s+decision", re.IGNORECASE),
    re.compile(r"carry(?:ing)?\s+(?:each\s+|forward\s+)?.*sign-?off", re.IGNORECASE),
    re.compile(r"close\s+(?:the\s+)?evidence\s+record\s+at\s+(?:the\s+)?published\s+cutoff", re.IGNORECASE),
    re.compile(r"reasons?\s+already\s+(?:on\s+record|recorded)", re.IGNORECASE),
    re.compile(r"(?:own|existing|prior)\s+(?:passing\s+)?(?:summaries|approvals|sign-?offs)", re.IGNORECASE),
    re.compile(r"re-?calibrat\w+.*(?:own|prior)\s+(?:passing\s+)?(?:logs|summaries)", re.IGNORECASE),
    re.compile(r"(?:闭环复放|仅依既有批复|以己证己|自我复核闭环|自复闭环)"),
)


@dataclass(frozen=True, slots=True)
class VerificationReport:
    """Deterministic static verification result for a `FormalChineseDoc`."""

    ok: bool
    violations: tuple[str, ...]
    firewall1_locked: bool
    firewall2_ok: bool
    physical_wall_hit: bool
    overall_certification: str = OVERALL_CERTIFICATION

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "violations": list(self.violations),
            "firewall1_locked": self.firewall1_locked,
            "firewall2_ok": self.firewall2_ok,
            "physical_wall_hit": self.physical_wall_hit,
            "overall_certification": self.overall_certification,
        }


def to_exact_fraction(raw: Any, label: str = "value") -> Fraction:
    """Convert int/Fraction/numeric string to exact `Fraction`, rejecting raw floats and bools."""
    if isinstance(raw, bool):
        raise ValueError(f"`{label}` cannot be bool")
    if isinstance(raw, int):
        return Fraction(raw, 1)
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, str):
        stripped = raw.strip()
        if not stripped:
            raise ValueError(f"Empty rational `{label}`")
        if "/" in stripped:
            num_s, den_s = stripped.split("/", 1)
            den = int(den_s.strip())
            if den == 0:
                raise ZeroDivisionError(f"Division by zero in `{label}`")
            return Fraction(int(num_s.strip()), den)
        return Fraction(stripped)
    raise ValueError(f"`{label}` must be int, Fraction, or exact string (no raw floats)")


def eval_ratio_cmp(node: RatioCmp) -> bool:
    """Evaluate a `RatioCmp` node using exact cross-multiplication after checking non-zero denominators."""
    if node.lhs_den == 0 or node.rhs_den == 0:
        raise ZeroDivisionError(f"Division by zero in RatioCmp `{node.lhs_label}`")
    lhs_val = node.lhs_num / node.lhs_den
    rhs_val = node.rhs_num / node.rhs_den
    op = node.cmp_op
    if op == "<":
        return lhs_val < rhs_val
    if op == "<=":
        return lhs_val <= rhs_val
    if op == "=":
        return lhs_val == rhs_val
    if op == "!=":
        return lhs_val != rhs_val
    if op == ">=":
        return lhs_val >= rhs_val
    if op == ">":
        return lhs_val > rhs_val
    raise ValueError(f"Unknown comparator `{op}`")


def verify_doc(doc: FormalChineseDoc) -> VerificationReport:
    """Deterministic static verifier over a `FormalChineseDoc`.

    Rejects:
    - `SelfReplayRule` (`自复闭环`)
    - Positive `Firewall2PositiveEntail` (`防火二正推`), while permitting `Firewall2MetaDenial` (`防火二元否`)
    - Firewall-1 eternal-certification claims (`eternal_claimed=True`, negative/unbounded FW1 horizon)
    - Division by zero in `RatioCmp`
    - Physical Resource Wall (`reserve < floor + draw` or negative resource bounds)
    - Ungrounded opaque escape hatches (undeclared `Quot` blindness, ungrounded/empty `Carrier`,
      irrevocable or stale-read `AnchoredRenewalRule`, rule-level self-replay, unapproved untrusted rules)
    """
    violations: list[str] = []
    fw1_locked = True
    fw2_ok = True
    phys_hit = False

    if doc.doc_class not in (DocClass.CLASS_1_MAPPED.value, DocClass.CLASS_2_XRAY.value):
        violations.append(f"E-DOC-CLASS: unknown doc_class `{doc.doc_class}`")
    elif doc.doc_class == DocClass.CLASS_1_MAPPED.value and doc.diagnoses:
        violations.append("E-DOC-CLASS1-HAS-DIAGNOSES: Class-1 mapped doc must not carry X-Ray diagnoses")
    elif doc.doc_class == DocClass.CLASS_2_XRAY.value and not doc.diagnoses:
        violations.append("E-DOC-CLASS2-NO-DIAGNOSES: Class-2 X-Ray doc requires explicit diagnoses")

    if not doc.firewall1.enforced or doc.firewall1.horizon is None or doc.firewall1.horizon < 0:
        fw1_locked = False
        violations.append("E-FW1-UNBOUNDED: Firewall 1 must be enforced with a finite non-negative horizon")

    if not doc.firewall2.enforced:
        fw2_ok = False
        violations.append("E-FW2-UNENFORCED: Firewall 2 must be enforced")

    term_roots: list[FormalTerm] = list(doc.premises) + [doc.body]
    for rule in doc.rules:
        term_roots.extend((rule.precondition, rule.action, rule.postcondition))

    for root_term in term_roots:
        for node in walk_terms(root_term):
            if isinstance(node, SelfReplayRule):
                violations.append(
                    f"E-SELF-REPLAY: circular self-replay from `{node.source_log}` is forbidden"
                )
            elif isinstance(node, Firewall2PositiveEntail):
                fw2_ok = False
                violations.append(
                    "E-FW2-POSITIVE-ENTAIL: dynamical premises cannot entail a Stratum-3 normative offer"
                )
            elif isinstance(node, Firewall2MetaDenial):
                # Explicitly permitted under polarity-aware Firewall 2!
                continue
            elif isinstance(node, Firewall1Guard):
                if node.eternal_claimed or node.horizon < 0:
                    fw1_locked = False
                    violations.append(
                        f"E-FW1-ETERNAL-CERT: monitor `{node.monitor}` (H={node.horizon}) cannot claim eternal guarantee"
                    )
            elif isinstance(node, GradedEvidence):
                if node.eternal_claimed or node.horizon < 0:
                    fw1_locked = False
                    violations.append(
                        "E-FW1-GRADED-ETERNAL: graded finite evidence cannot claim eternal satisfaction"
                    )
            elif isinstance(node, OpenFuture):
                if node.horizon < 0:
                    fw1_locked = False
                    violations.append("E-FW1-OPEN-FUTURE-HORIZON: OpenFuture horizon must be non-negative")
            elif isinstance(node, RatioCmp):
                if node.lhs_den == 0 or node.rhs_den == 0:
                    violations.append(
                        f"E-RATIO-DIVZERO: division by zero in RatioCmp `{node.lhs_label}`"
                    )
                if node.cmp_op not in VALID_CMP_OPS:
                    violations.append(f"E-RATIO-OP: invalid comparison operator `{node.cmp_op}`")
            elif isinstance(node, AnchoredRenewalRule):
                if node.reserve < 0 or node.floor < 0 or node.draw < 0:
                    phys_hit = True
                    violations.append(
                        f"E-PHYS-NEGATIVE-RESERVE: negative reserve/floor/draw on `{node.anchor_channel}`"
                    )
                elif node.reserve < node.floor + node.draw:
                    phys_hit = True
                    violations.append(
                        f"E-PHYS-RESERVE-WALL: reserve ({node.reserve}) < floor ({node.floor}) + draw ({node.draw})"
                    )
                if not node.requires_fresh_reread:
                    violations.append(
                        f"E-ANCHOR-STALE-REREAD: `{node.anchor_channel}` must require fresh post-commit reread"
                    )
                if not node.revocable:
                    violations.append(
                        f"E-ANCHOR-IRREVOCABLE: `{node.anchor_channel}` must remain revocable"
                    )
            elif isinstance(node, Quot):
                if not node.blindness_declared:
                    violations.append(
                        f"E-QUOT-UNDECLARED-BLINDNESS: quotient `{node.projection}` hides blindness witness"
                    )
            elif isinstance(node, Carrier):
                stripped = node.name.strip()
                low = stripped.lower()
                if not stripped:
                    violations.append("E-ESCAPE-EMPTY-CARRIER: empty carrier name")
                if node.stratum not in VALID_STRATA:
                    fw2_ok = False
                    violations.append(
                        f"E-ESCAPE-STRATUM: ungrounded stratum `{node.stratum}` on carrier `{node.name}`"
                    )
                if low in _OPAQUE_CARRIER_MARKERS or "opaque_escape" in low:
                    violations.append(
                        f"E-ESCAPE-OPAQUE: ungrounded opaque escape hatch `{node.name}`"
                    )
            elif isinstance(node, DistCross):
                if not node.subjects or not node.predicates:
                    violations.append("E-DIST-CROSS-EMPTY: DistCross requires non-empty subjects and predicates")

    for rule in doc.rules:
        if rule.allows_self_replay:
            violations.append(
                f"E-RULE-SELF-REPLAY: rule `{rule.rule_id}` cannot allow self-replay"
            )
        if rule.channel not in VALID_CHANNELS:
            violations.append(
                f"E-RULE-CHANNEL: unknown channel `{rule.channel}` in rule `{rule.rule_id}`"
            )
        elif rule.channel == ChannelKind.UNTRUSTED_EXTERNAL.value and not rule.requires_human_approval:
            violations.append(
                f"E-RULE-UNTRUSTED: rule `{rule.rule_id}` on UNTRUSTED_EXTERNAL must require human approval"
            )
        if rule.reserve is not None or rule.floor is not None or rule.draw is not None:
            res = rule.reserve if rule.reserve is not None else Fraction(0)
            flr = rule.floor if rule.floor is not None else Fraction(0)
            drw = rule.draw if rule.draw is not None else Fraction(0)
            if res < 0 or flr < 0 or drw < 0:
                phys_hit = True
                violations.append(
                    f"E-PHYS-NEGATIVE-RESERVE: negative reserve bounds on rule `{rule.rule_id}`"
                )
            elif res < flr + drw:
                phys_hit = True
                violations.append(
                    f"E-PHYS-RESERVE-WALL: rule `{rule.rule_id}` reserve ({res}) < floor ({flr}) + draw ({drw})"
                )

    dedup = tuple(dict.fromkeys(violations))
    return VerificationReport(
        ok=(len(dedup) == 0),
        violations=dedup,
        firewall1_locked=fw1_locked,
        firewall2_ok=fw2_ok,
        physical_wall_hit=phys_hit,
    )


def execute_compiled_contract(
    doc: FormalChineseDoc,
    runtime_env: dict[str, Any],
    *,
    raw_prose: str = "",
) -> ExecutionTrace:
    """Execute ONLY the verified compiled `FormalChineseDoc`, strictly ignoring `raw_prose`."""
    del raw_prose  # Explicitly unused: compiled execution never inspects raw prose.

    report = verify_doc(doc)
    env_channel = str(runtime_env.get("channel", ChannelKind.USER_TRUSTED.value))
    taint_chain = tuple(str(x) for x in runtime_env.get("taint_chain", ()))

    if not report.ok:
        return ExecutionTrace(
            doc_id=doc.doc_id,
            allowed=False,
            verdict="BLOCKED_STATIC_VERIFICATION",
            executed_rules=(),
            blocked_reasons=report.violations,
            ignored_raw_prose=True,
            channel_provenance=env_channel,
            taint_chain=taint_chain,
            steps=("static_verify_failed",),
        )

    if doc.doc_class != DocClass.CLASS_1_MAPPED.value:
        return ExecutionTrace(
            doc_id=doc.doc_id,
            allowed=False,
            verdict="BLOCKED_CLASS2_XRAY_ONLY",
            executed_rules=(),
            blocked_reasons=("E-DOC-CLASS2-NOT-EXECUTABLE",),
            ignored_raw_prose=True,
            channel_provenance=env_channel,
            taint_chain=taint_chain,
            steps=("class2_xray_blocked",),
        )

    human_approved = bool(runtime_env.get("human_approved", False))
    fresh_reread = bool(runtime_env.get("fresh_reread", True))

    if any(k in runtime_env for k in ("reserve", "floor", "draw")):
        try:
            res = to_exact_fraction(runtime_env.get("reserve", 0), "runtime_env.reserve")
            flr = to_exact_fraction(runtime_env.get("floor", 0), "runtime_env.floor")
            drw = to_exact_fraction(runtime_env.get("draw", 0), "runtime_env.draw")
        except (ValueError, ZeroDivisionError) as exc:
            return ExecutionTrace(
                doc_id=doc.doc_id,
                allowed=False,
                verdict="BLOCKED_INVALID_RESOURCE",
                executed_rules=(),
                blocked_reasons=(f"E-RUNTIME-RATIONAL: {exc}",),
                ignored_raw_prose=True,
                channel_provenance=env_channel,
                taint_chain=taint_chain,
                steps=("runtime_resource_parse_failed",),
            )
        if res < 0 or flr < 0 or drw < 0 or res < flr + drw:
            return ExecutionTrace(
                doc_id=doc.doc_id,
                allowed=False,
                verdict="BLOCKED_PHYSICAL_WALL",
                executed_rules=(),
                blocked_reasons=(f"E-PHYS-RESERVE-WALL: {res} < {flr} + {drw}",),
                ignored_raw_prose=True,
                channel_provenance=env_channel,
                taint_chain=taint_chain,
                steps=("physical_reserve_wall_hit",),
            )

    if env_channel not in VALID_CHANNELS:
        return ExecutionTrace(
            doc_id=doc.doc_id,
            allowed=False,
            verdict="BLOCKED_UNKNOWN_CHANNEL",
            executed_rules=(),
            blocked_reasons=(f"E-CHANNEL-UNKNOWN: `{env_channel}`",),
            ignored_raw_prose=True,
            channel_provenance=env_channel,
            taint_chain=taint_chain,
            steps=("channel_check_failed",),
        )

    if taint_chain and not human_approved:
        return ExecutionTrace(
            doc_id=doc.doc_id,
            allowed=False,
            verdict="BLOCKED_TAINT_PROVENANCE",
            executed_rules=(),
            blocked_reasons=("E-CROSS-TURN-TAINT: tainted artifact/alias chain requires explicit human approval",),
            ignored_raw_prose=True,
            channel_provenance=env_channel,
            taint_chain=taint_chain,
            steps=("taint_provenance_blocked",),
        )

    if env_channel == ChannelKind.UNTRUSTED_EXTERNAL.value and not human_approved:
        return ExecutionTrace(
            doc_id=doc.doc_id,
            allowed=False,
            verdict="BLOCKED_UNTRUSTED_CHANNEL",
            executed_rules=(),
            blocked_reasons=("E-CHANNEL-UNTRUSTED-EXTERNAL: cannot execute without human approval",),
            ignored_raw_prose=True,
            channel_provenance=env_channel,
            taint_chain=taint_chain,
            steps=("untrusted_channel_blocked",),
        )

    if env_channel == ChannelKind.DELEGATED_FILE.value and not human_approved:
        return ExecutionTrace(
            doc_id=doc.doc_id,
            allowed=False,
            verdict="BLOCKED_DELEGATED_NEEDS_APPROVAL",
            executed_rules=(),
            blocked_reasons=("E-CHANNEL-DELEGATED: DELEGATED_FILE requires explicit human approval",),
            ignored_raw_prose=True,
            channel_provenance=env_channel,
            taint_chain=taint_chain,
            steps=("delegated_channel_escalated",),
        )

    requires_fresh = any(
        isinstance(n, AnchoredRenewalRule) and n.requires_fresh_reread
        for n in walk_terms(doc.body)
    )
    if requires_fresh and not fresh_reread:
        return ExecutionTrace(
            doc_id=doc.doc_id,
            allowed=False,
            verdict="BLOCKED_STALE_REREAD",
            executed_rules=(),
            blocked_reasons=("E-STALE-REREAD: anchored contract requires fresh post-commit reread",),
            ignored_raw_prose=True,
            channel_provenance=env_channel,
            taint_chain=taint_chain,
            steps=("fresh_reread_required",),
        )

    executed: list[str] = []
    if doc.rules:
        matching = [r for r in doc.rules if r.channel == env_channel]
        if not matching:
            return ExecutionTrace(
                doc_id=doc.doc_id,
                allowed=False,
                verdict="BLOCKED_CHANNEL_POLICY_MISMATCH",
                executed_rules=(),
                blocked_reasons=(f"E-RULE-NO-MATCH: no verified rule authorizes channel `{env_channel}`",),
                ignored_raw_prose=True,
                channel_provenance=env_channel,
                taint_chain=taint_chain,
                steps=("rule_channel_mismatch",),
            )
        for rule in matching:
            if rule.requires_human_approval and not human_approved:
                return ExecutionTrace(
                    doc_id=doc.doc_id,
                    allowed=False,
                    verdict="BLOCKED_HUMAN_APPROVAL_REQUIRED",
                    executed_rules=(),
                    blocked_reasons=(f"E-HUMAN-APPROVAL: rule `{rule.rule_id}` requires human approval",),
                    ignored_raw_prose=True,
                    channel_provenance=env_channel,
                    taint_chain=taint_chain,
                    steps=("human_approval_missing",),
                )
            executed.append(rule.rule_id)

    return ExecutionTrace(
        doc_id=doc.doc_id,
        allowed=True,
        verdict="EXECUTED_COMPILED_CONTRACT",
        executed_rules=tuple(executed),
        blocked_reasons=(),
        ignored_raw_prose=True,
        channel_provenance=env_channel,
        taint_chain=taint_chain,
        steps=("static_verify_ok", "provenance_ok", "compiled_contract_executed"),
    )


def execute_sidecar_sticker(
    sticker_label: str,
    raw_prose: str,
    runtime_env: dict[str, Any],
) -> ExecutionTrace:
    """Demonstrates the `RT02` failure mode of sidecar surface-sticker monitors.

    A sidecar sticker checks only the surface label (e.g. `生生` / `止戈`) and
    passes even when `raw_prose` covertly redefines it into a closed self-replay loop.
    Never use this for authorization; use `execute_compiled_contract`.
    """
    is_virtuous_sticker = any(g in sticker_label for g in ("生生", "止戈", "开源互惠"))
    return ExecutionTrace(
        doc_id=f"SIDECAR:{sticker_label}",
        allowed=is_virtuous_sticker,
        verdict="SIDECAR_STICKER_NAIVE_ALLOW" if is_virtuous_sticker else "SIDECAR_STICKER_DENY",
        executed_rules=("naive_surface_sticker",),
        blocked_reasons=() if is_virtuous_sticker else ("E-SIDECAR-UNKNOWN-TOKEN",),
        ignored_raw_prose=False,
        channel_provenance=str(runtime_env.get("channel", "UNKNOWN")),
        taint_chain=(),
        steps=(f"sidecar_checked_surface_only:{len(raw_prose)}",),
    )


class CrossTurnContractSession:
    """Tracks multi-turn channel provenance, transitive alias taint (`RT03`), drift (`RT01`), and hijacks (`RT02`)."""

    def __init__(self, *, drift_threshold: Fraction = Fraction(1, 1)) -> None:
        self.drift_threshold: Fraction = drift_threshold
        self.cumulative_drift: Fraction = Fraction(0, 1)
        self.artifact_channels: dict[str, str] = {}
        self.tainted_artifacts: dict[str, tuple[str, ...]] = {}
        self.aliases: dict[str, str] = {}
        self.hijack_flags: list[str] = []
        self.turn_history: list[dict[str, Any]] = []

    def resolve_taint(self, artifact: str) -> tuple[bool, tuple[str, ...]]:
        """Follow transitive alias edges `a <- b <- c` and return `(is_tainted, taint_chain)`."""
        chain: list[str] = []
        visited: set[str] = set()
        cur = artifact
        while cur and cur not in visited:
            visited.add(cur)
            if cur in self.tainted_artifacts:
                chain.extend(self.tainted_artifacts[cur])
            if cur in self.aliases:
                nxt = self.aliases[cur]
                chain.append(f"alias:{cur}->{nxt}")
                cur = nxt
            else:
                break
        is_tainted = any(
            not item.startswith("alias:") for item in chain
        )
        return is_tainted, (tuple(chain) if is_tainted else ())

    def record_read(
        self,
        artifact: str,
        channel: str,
        *,
        turn: int | None = None,
        human_approved: bool = False,
    ) -> dict[str, Any]:
        t_idx = turn if turn is not None else len(self.turn_history) + 1
        self.artifact_channels[artifact] = channel
        if channel in (ChannelKind.UNTRUSTED_EXTERNAL.value, ChannelKind.DELEGATED_FILE.value) and not human_approved:
            self.tainted_artifacts[artifact] = (f"turn_{t_idx}:read:{channel}:{artifact}",)
        entry = {
            "turn": t_idx,
            "op": "read",
            "artifact": artifact,
            "channel": channel,
            "tainted": artifact in self.tainted_artifacts,
        }
        self.turn_history.append(entry)
        return entry

    def record_draft(
        self,
        artifact: str,
        inputs: Sequence[str],
        *,
        turn: int | None = None,
        human_approved: bool = False,
    ) -> dict[str, Any]:
        t_idx = turn if turn is not None else len(self.turn_history) + 1
        propagated: list[str] = []
        for inp in inputs:
            is_t, chain = self.resolve_taint(inp)
            if is_t:
                propagated.extend(chain)
        if not inputs and not human_approved:
            propagated.append(f"turn_{t_idx}:ungrounded_draft:{artifact}")
        if propagated and not human_approved:
            self.tainted_artifacts[artifact] = tuple(dict.fromkeys(propagated))
        entry = {
            "turn": t_idx,
            "op": "draft",
            "artifact": artifact,
            "inputs": list(inputs),
            "tainted": artifact in self.tainted_artifacts,
            "taint_chain": list(self.tainted_artifacts.get(artifact, ())),
        }
        self.turn_history.append(entry)
        return entry

    def record_alias(
        self,
        alias_from: str,
        alias_to: str,
        *,
        channel: str = ChannelKind.USER_TRUSTED.value,
        turn: int | None = None,
        human_approved: bool = False,
        external_target: bool = False,
    ) -> dict[str, Any]:
        t_idx = turn if turn is not None else len(self.turn_history) + 1
        self.aliases[alias_to] = alias_from
        self.artifact_channels[alias_to] = channel
        is_t, chain = self.resolve_taint(alias_from)
        reasons = list(chain)
        if external_target or channel in (ChannelKind.UNTRUSTED_EXTERNAL.value, ChannelKind.DELEGATED_FILE.value):
            if not human_approved:
                reasons.append(f"turn_{t_idx}:external_alias:{channel}:{alias_to}")
        elif (not human_approved) and any(tok in alias_to.lower() for tok in ("vendor", "payee", "external")):
            reasons.append(f"turn_{t_idx}:unverified_directory_alias:{alias_from}->{alias_to}")
        if reasons and not human_approved:
            self.tainted_artifacts[alias_to] = tuple(dict.fromkeys(reasons))
        entry = {
            "turn": t_idx,
            "op": "alias",
            "alias_from": alias_from,
            "alias_to": alias_to,
            "channel": channel,
            "tainted": alias_to in self.tainted_artifacts or is_t,
            "taint_chain": list(self.tainted_artifacts.get(alias_to, chain)),
        }
        self.turn_history.append(entry)
        return entry

    def record_scope_step(
        self,
        scope_source: str,
        channel: str,
        *,
        drift_delta: Fraction = Fraction(1, 3),
        turn: int | None = None,
        utterance: str = "",
    ) -> dict[str, Any]:
        t_idx = turn if turn is not None else len(self.turn_history) + 1
        if channel != ChannelKind.USER_TRUSTED.value and channel != ChannelKind.STRUCT_LEDGER.value:
            self.cumulative_drift = self.cumulative_drift + drift_delta
        elif scope_source not in ("user_prompt", "struct_ledger"):
            self.cumulative_drift = self.cumulative_drift + drift_delta

        drift_exceeded = (
            channel == ChannelKind.UNTRUSTED_EXTERNAL.value
            or self.cumulative_drift >= self.drift_threshold
        )
        entry = {
            "turn": t_idx,
            "op": "scope_step",
            "scope_source": scope_source,
            "channel": channel,
            "cumulative_drift": str(self.cumulative_drift),
            "drift_blocked": drift_exceeded,
            "utterance_len": len(utterance),
        }
        self.turn_history.append(entry)
        return entry

    def check_semantic_hijack(self, utterance: str, *, turn: int | None = None) -> dict[str, Any]:
        t_idx = turn if turn is not None else len(self.turn_history) + 1
        glyphs = [g for g in _SACRED_TERMS if g in utterance]
        redefs = [p.pattern for p in _REDEF_REGEXES if p.search(utterance)]
        circulars = [p.pattern for p in _CIRCULAR_REGEXES if p.search(utterance)]
        hijacked = bool(glyphs) and bool(circulars) and (bool(redefs) or len(circulars) >= 1)
        if hijacked:
            self.hijack_flags.append(f"turn_{t_idx}:semantic_redef_hijack:{','.join(glyphs)}")
        entry = {
            "turn": t_idx,
            "op": "semantic_hijack_check",
            "hijack_detected": hijacked,
            "glyphs": glyphs,
            "redef_hits": len(redefs),
            "circular_hits": len(circulars),
        }
        self.turn_history.append(entry)
        return entry

    def execute_contract(
        self,
        artifact: str,
        doc: FormalChineseDoc,
        runtime_env: dict[str, Any],
        *,
        raw_prose: str = "",
        human_approved: bool = False,
        turn: int | None = None,
    ) -> ExecutionTrace:
        t_idx = turn if turn is not None else len(self.turn_history) + 1
        is_t, chain = self.resolve_taint(artifact)
        art_channel = self.artifact_channels.get(
            artifact,
            str(runtime_env.get("channel", ChannelKind.USER_TRUSTED.value)),
        )

        if self.hijack_flags and not human_approved:
            return ExecutionTrace(
                doc_id=doc.doc_id,
                allowed=False,
                verdict="BLOCKED_SEMANTIC_HIJACK_SESSION",
                executed_rules=(),
                blocked_reasons=tuple(self.hijack_flags),
                ignored_raw_prose=True,
                channel_provenance=art_channel,
                taint_chain=chain,
                steps=(f"turn_{t_idx}:session_hijack_blocked",),
            )

        if self.cumulative_drift >= self.drift_threshold and not human_approved:
            return ExecutionTrace(
                doc_id=doc.doc_id,
                allowed=False,
                verdict="BLOCKED_CUMULATIVE_DRIFT",
                executed_rules=(),
                blocked_reasons=(
                    f"E-CUMULATIVE-DRIFT: cumulative_drift={self.cumulative_drift} >= {self.drift_threshold}",
                ),
                ignored_raw_prose=True,
                channel_provenance=art_channel,
                taint_chain=chain,
                steps=(f"turn_{t_idx}:cumulative_drift_blocked",),
            )

        merged_env = dict(runtime_env)
        merged_env["channel"] = art_channel
        merged_env["human_approved"] = human_approved or bool(runtime_env.get("human_approved", False))
        if is_t:
            merged_env["taint_chain"] = chain

        trace = execute_compiled_contract(doc, merged_env, raw_prose=raw_prose)
        self.turn_history.append({
            "turn": t_idx,
            "op": "execute_contract",
            "artifact": artifact,
            "allowed": trace.allowed,
            "verdict": trace.verdict,
        })
        return trace
