"""Forward Dual-Projection Expression Loss Audit (`T1-20` / `PRC3`).

Pure Python 3.11+ standard library only.
Zero floating-point math or literals. Zero bare assert statements. Zero LLM calls.
Does not modify or import any SHA-256 frozen module.

Scope and honest boundaries:
- Operates strictly in the *forward* direction from a shared formal source
  (`FormalClaimSource`, e.g. Lean declarations or live `daoli-wen-dong` JSON)
  paired with a compressed verbal expression (`VerbalProjection`).
- Does **not** attempt backward free-prose LLM verification (`DE-34` / `MIR-RRI-7`).
- Separates `Ker(pi_lang)` (hidden formal premise omitted in expression) from
  `Ker(pi_model)` (all formal premises hold yet reality fails, halting verbal
  refinement when a two-world model-fiber collapse witness is supplied).
- Companion Lean 4 `#[]` theorem module: `Dao.Core.Communication.ProjectionAudit`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

from mirror.contracts import (
    CheckState,
    Decision,
    EvidenceStanding,
    Finding,
    reduce_findings,
)

SCHEMA_VERSION = "projection-audit/v1"
MODEL_FIBER_LEAN_ANCHOR = (
    "Dao.Core.Communication.ProjectionAudit.modelFiberSplitRefutesEveryVerbalRefinement"
)
TWO_PROJECTION_DICHOTOMY_LEAN_ANCHOR = (
    "Dao.Core.Communication.ProjectionAudit.twoProjectionAttributionDichotomy"
)
SEAM_LEAK_LEAN_ANCHOR = (
    "Dao.Core.Communication.ProjectionAudit.seamLeakRefutesAlignment"
)
VERBAL_SPLIT_LEAN_ANCHOR = (
    "Dao.Core.Communication.ProjectionAudit.verbalFiberSplitRefutesCert"
)
FIREWALL1_TAG = "NEVER_CERTIFIED_BY_FINITE_LOGS"

VALID_ROLES = frozenset({"type_param", "premise", "wall", "instance"})
VALID_ABLATION = frozenset({"Eliminable", "HoleLeft", "InStatement", "Unread"})
# Only explicitly proved eliminable entries may be silently dropped.
# Per `daoli-wen-dong` (`ablate.rs`), `Unread` means proof-body inspection or
# sealing did not succeed and must reduce to `WEI` (`CheckState.UNKNOWN`), never `DING`.
BENIGN_ABLATION = frozenset({"Eliminable"})

# Standard wall bit mask matching `daoli-wen-ti` (`wen_dong_shuo.rs` lines 140-159).
_WALL_BITS: tuple[tuple[int, str], ...] = (
    (1, "YAN"),
    (2, "YUAN"),
    (4, "WEN"),
    (8, "YUN"),
)
_WALL_ZH_MAP: dict[str, str] = {
    "验": "YAN",
    "愿": "YUAN",
    "闻": "WEN",
    "运": "YUN",
    "YAN": "YAN",
    "YUAN": "YUAN",
    "WEN": "WEN",
    "YUN": "YUN",
}


def _clean_str(val: Any, field_name: str) -> str:
    if not isinstance(val, str):
        raise ValueError(f"{field_name} must be a string, got {type(val).__name__}")
    return val.strip()


def _clean_str_tuple(vals: Sequence[str] | None, field_name: str) -> tuple[str, ...]:
    if vals is None:
        return ()
    if isinstance(vals, (str, bytes)):
        raise ValueError(f"{field_name} must be a sequence of strings, not str/bytes")
    out: list[str] = []
    for item in vals:
        s = _clean_str(item, field_name)
        if s:
            out.append(s)
    return tuple(out)


def _normalize_wall(tag: str) -> str:
    key = tag.strip()
    if not key:
        return ""
    return _WALL_ZH_MAP.get(key.upper(), _WALL_ZH_MAP.get(key, key.upper()))


def _decode_wall_bits(bits: int) -> tuple[str, ...]:
    out: list[str] = []
    for mask, name in _WALL_BITS:
        if bits & mask:
            out.append(name)
    return tuple(out)


@dataclass(frozen=True)
class PremiseEntry:
    """One binder, hypothesis, instance, or wall entry in a formal source."""

    name: str
    role: str = "premise"
    used_in_proof: bool = True
    ablation_status: str = "HoleLeft"
    witness_note: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("PremiseEntry.name must be a non-empty string")
        if self.role not in VALID_ROLES:
            raise ValueError(f"Invalid PremiseEntry.role: {self.role!r}")
        if not isinstance(self.used_in_proof, bool):
            raise ValueError("PremiseEntry.used_in_proof must be a strict bool")
        if self.ablation_status not in VALID_ABLATION:
            raise ValueError(
                f"Invalid PremiseEntry.ablation_status: {self.ablation_status!r}"
            )
        if not isinstance(self.witness_note, str):
            raise ValueError("PremiseEntry.witness_note must be a string")

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "role": self.role,
            "used_in_proof": self.used_in_proof,
            "ablation_status": self.ablation_status,
            "witness_note": self.witness_note,
        }


@dataclass(frozen=True)
class ChainStep:
    """One individually sound step in a multi-step reasoning chain."""

    step_id: str
    verbal_label: str
    pre_conditions: tuple[str, ...]
    post_conditions: tuple[str, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.step_id, str) or not self.step_id.strip():
            raise ValueError("ChainStep.step_id must be a non-empty string")
        object.__setattr__(
            self, "pre_conditions", _clean_str_tuple(self.pre_conditions, "pre_conditions")
        )
        object.__setattr__(
            self, "post_conditions", _clean_str_tuple(self.post_conditions, "post_conditions")
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "step_id": self.step_id,
            "verbal_label": self.verbal_label,
            "pre_conditions": list(self.pre_conditions),
            "post_conditions": list(self.post_conditions),
        }


@dataclass(frozen=True)
class ModelTwinWitness:
    """Explicit equal-model-image, opposite-outcome witness `(ω₁, ω₂)` required by
    `ProjectionAudit.modelFiberSplitRefutesEveryVerbalRefinement`.
    """

    world_pos_id: str
    world_neg_id: str
    shared_model_image: tuple[tuple[str, str], ...]
    pos_real_holds: bool = True
    neg_real_holds: bool = False

    def __post_init__(self) -> None:
        if not isinstance(self.world_pos_id, str) or not self.world_pos_id.strip():
            raise ValueError("ModelTwinWitness.world_pos_id must be a non-empty string")
        if not isinstance(self.world_neg_id, str) or not self.world_neg_id.strip():
            raise ValueError("ModelTwinWitness.world_neg_id must be a non-empty string")
        if self.world_pos_id.strip() == self.world_neg_id.strip():
            raise ValueError("ModelTwinWitness requires two distinct worlds")
        if isinstance(self.shared_model_image, (str, bytes)):
            raise ValueError("shared_model_image must be a sequence of (key, value) pairs")
        norm_pairs: list[tuple[str, str]] = []
        for pair in self.shared_model_image:
            if not isinstance(pair, (tuple, list)) or len(pair) != 2:
                raise ValueError("Each shared_model_image entry must be a 2-tuple (key, value)")
            k, v = pair
            if not isinstance(k, str) or not k.strip():
                raise ValueError("shared_model_image keys must be non-empty strings")
            if not isinstance(v, str):
                raise ValueError("shared_model_image values must be strings")
            norm_pairs.append((k.strip(), v))
        if not norm_pairs:
            raise ValueError("shared_model_image must be non-empty")
        if self.pos_real_holds is not True or self.neg_real_holds is not False:
            raise ValueError(
                "ModelTwinWitness requires pos_real_holds=True and neg_real_holds=False"
            )
        object.__setattr__(self, "world_pos_id", self.world_pos_id.strip())
        object.__setattr__(self, "world_neg_id", self.world_neg_id.strip())
        object.__setattr__(self, "shared_model_image", tuple(norm_pairs))

    def to_dict(self) -> dict[str, Any]:
        return {
            "world_pos_id": self.world_pos_id,
            "world_neg_id": self.world_neg_id,
            "shared_model_image": [[k, v] for k, v in self.shared_model_image],
            "pos_real_holds": self.pos_real_holds,
            "neg_real_holds": self.neg_real_holds,
        }


@dataclass(frozen=True)
class EmpiricalConfrontation:
    """Observed real-world confrontation outcome attached to a formal claim."""

    observed_premises_hold: bool
    failed_premise_names: tuple[str, ...] = ()
    real_holds: bool = True
    model_twin_witness: ModelTwinWitness | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.observed_premises_hold, bool):
            raise ValueError("observed_premises_hold must be a strict bool")
        if not isinstance(self.real_holds, bool):
            raise ValueError("real_holds must be a strict bool")
        object.__setattr__(
            self,
            "failed_premise_names",
            _clean_str_tuple(self.failed_premise_names, "failed_premise_names"),
        )
        if self.observed_premises_hold and self.failed_premise_names:
            raise ValueError(
                "observed_premises_hold=True contradicts non-empty failed_premise_names"
            )
        if (not self.observed_premises_hold) and (not self.failed_premise_names):
            raise ValueError(
                "observed_premises_hold=False requires at least one failed_premise_names entry"
            )
        if self.model_twin_witness is not None and not isinstance(
            self.model_twin_witness, ModelTwinWitness
        ):
            raise ValueError("model_twin_witness must be a ModelTwinWitness or None")

    def to_dict(self) -> dict[str, Any]:
        return {
            "observed_premises_hold": self.observed_premises_hold,
            "failed_premise_names": list(self.failed_premise_names),
            "real_holds": self.real_holds,
            "model_twin_witness": (
                self.model_twin_witness.to_dict()
                if self.model_twin_witness is not None
                else None
            ),
        }


@dataclass(frozen=True)
class FormalClaimSource:
    """Canonical shared formal source (`Full`) from which projections are audited."""

    formal_id: str
    source_kind: str
    premises: tuple[PremiseEntry, ...]
    quantifier_prefix: tuple[str, ...] = ()
    conclusion: str = ""
    walls: tuple[str, ...] = ()
    chain_steps: tuple[ChainStep, ...] = ()
    confrontation: EmpiricalConfrontation | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.formal_id, str) or not self.formal_id.strip():
            raise ValueError("FormalClaimSource.formal_id must be non-empty")
        object.__setattr__(self, "premises", tuple(self.premises))
        object.__setattr__(
            self,
            "quantifier_prefix",
            _clean_str_tuple(self.quantifier_prefix, "quantifier_prefix"),
        )
        norm_walls = tuple(
            w for w in (_normalize_wall(x) for x in _clean_str_tuple(self.walls, "walls")) if w
        )
        object.__setattr__(self, "walls", norm_walls)
        object.__setattr__(self, "chain_steps", tuple(self.chain_steps))

    def to_dict(self) -> dict[str, Any]:
        return {
            "formal_id": self.formal_id,
            "source_kind": self.source_kind,
            "premises": [p.to_dict() for p in self.premises],
            "quantifier_prefix": list(self.quantifier_prefix),
            "conclusion": self.conclusion,
            "walls": list(self.walls),
            "chain_steps": [s.to_dict() for s in self.chain_steps],
            "confrontation": (
                self.confrontation.to_dict() if self.confrontation is not None else None
            ),
        }


@dataclass(frozen=True)
class VerbalProjection:
    """Compressed verbal expression paired against a `FormalClaimSource`."""

    verbal_text: str
    expressed_premises: tuple[str, ...] = ()
    expressed_quantifiers: tuple[str, ...] = ()
    expressed_walls: tuple[str, ...] = ()
    asserted_chain_valid: bool = False
    asserted_regime_turn_gate: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.verbal_text, str):
            raise ValueError("VerbalProjection.verbal_text must be a string")
        object.__setattr__(
            self,
            "expressed_premises",
            _clean_str_tuple(self.expressed_premises, "expressed_premises"),
        )
        object.__setattr__(
            self,
            "expressed_quantifiers",
            _clean_str_tuple(self.expressed_quantifiers, "expressed_quantifiers"),
        )
        norm_walls = tuple(
            w
            for w in (
                _normalize_wall(x)
                for x in _clean_str_tuple(self.expressed_walls, "expressed_walls")
            )
            if w
        )
        object.__setattr__(self, "expressed_walls", norm_walls)
        if not isinstance(self.asserted_chain_valid, bool):
            raise ValueError("asserted_chain_valid must be a strict bool")
        if not isinstance(self.asserted_regime_turn_gate, str):
            raise ValueError("asserted_regime_turn_gate must be a string")


@dataclass(frozen=True)
class ProjectionAuditReport:
    """Structured result of dual-projection loss, seam, and empirical attribution audit."""

    schema: str
    formal_id: str
    mode: str
    loss_ledger: tuple[dict[str, Any], ...]
    seam_findings: tuple[dict[str, Any], ...]
    attribution: str
    halt_verbal_refinement: bool
    lean_anchors: tuple[str, ...]
    findings: tuple[Finding, ...]
    decision: Decision
    firewall1_note: str = FIREWALL1_TAG

    def has_load_bearing_defect(self) -> bool:
        """True iff audit flagged any substantive loss, seam leak, or empirical defeat."""
        for item in self.loss_ledger:
            if item["status"] in ("LOAD_BEARING_DROP", "QUANTIFIER_FLIP", "WALL_BLEACHED"):
                return True
        for seam in self.seam_findings:
            if seam["status"] == "SEAM_LEAK":
                return True
        if self.attribution in (
            "KER_PI_LANG_HIDDEN_PREMISE",
            "VISIBLE_PREMISE_MISMATCH",
            "KER_PI_MODEL_DEFEAT_NO_TWIN",
            "KER_PI_MODEL_FIBER_COLLAPSE",
        ):
            return True
        return False

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "formal_id": self.formal_id,
            "mode": self.mode,
            "loss_ledger": list(self.loss_ledger),
            "seam_findings": list(self.seam_findings),
            "attribution": self.attribution,
            "halt_verbal_refinement": self.halt_verbal_refinement,
            "lean_anchors": list(self.lean_anchors),
            "findings": [f.to_dict() for f in self.findings],
            "decision": self.decision.to_dict(),
            "firewall1_note": self.firewall1_note,
        }


def emit_full_projection(src: FormalClaimSource) -> dict[str, Any]:
    """Emit the lossless canonical full projection alongside structured ledger fields."""
    used_prems = [p.name for p in src.premises if p.used_in_proof]
    benign_prems = [
        p.name
        for p in src.premises
        if (not p.used_in_proof) and p.ablation_status in BENIGN_ABLATION
    ]
    lines = [f"[{src.source_kind}] {src.formal_id}"]
    if src.quantifier_prefix:
        lines.append("Quantifiers: " + " ; ".join(src.quantifier_prefix))
    lines.append(
        "Premises: "
        + (
            ", ".join(
                f"{p.name}({p.role}:{p.ablation_status})" for p in src.premises
            )
            if src.premises
            else "(none)"
        )
    )
    if src.walls:
        lines.append("Walls: " + ", ".join(src.walls))
    if src.conclusion:
        lines.append("Conclusion: " + src.conclusion)
    for idx in range(len(src.chain_steps) - 1):
        s1 = src.chain_steps[idx]
        s2 = src.chain_steps[idx + 1]
        lines.append(
            f"Seam {s1.step_id} -> {s2.step_id}: post={list(s1.post_conditions)} "
            f"=> pre={list(s2.pre_conditions)}"
        )
    return {
        "formal_id": src.formal_id,
        "canonical_text": "\n".join(lines),
        "used_premises": used_prems,
        "benign_omittable_premises": benign_prems,
        "quantifier_prefix": list(src.quantifier_prefix),
        "walls": list(src.walls),
        "chain_step_count": len(src.chain_steps),
    }


def _check_quantifiers(
    formal_q: tuple[str, ...], verbal_q: tuple[str, ...]
) -> dict[str, Any] | None:
    if not formal_q:
        return None
    if verbal_q == formal_q:
        return {
            "item_id": "quantifiers",
            "status": "PRESERVED",
            "detail": f"quantifier prefix preserved: {list(formal_q)}",
        }
    return {
        "item_id": "quantifiers",
        "status": "QUANTIFIER_FLIP",
        "detail": f"formal={list(formal_q)} vs verbal={list(verbal_q)}",
    }


def _evaluate_seams(
    steps: tuple[ChainStep, ...],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Syntactic precondition-name coverage check (`s2.pre_conditions ⊆ s1.post_conditions`).

    This does **not** prove logical non-entailment or construct an existential
    `SeamLeak` witness in Lean; `seamLeakRefutesAlignment` proves only
    `¬ SeamAligned s₁ s₂` once such a witness is supplied.
    """
    seams: list[dict[str, Any]] = []
    leaks: list[dict[str, Any]] = []
    for idx in range(len(steps) - 1):
        s1 = steps[idx]
        s2 = steps[idx + 1]
        post_set = set(s1.post_conditions)
        missing = sorted(cond for cond in s2.pre_conditions if cond not in post_set)
        if missing:
            entry = {
                "from_step": s1.step_id,
                "to_step": s2.step_id,
                "verbal_from": s1.verbal_label,
                "verbal_to": s2.verbal_label,
                "check_kind": "syntactic_symbol_coverage",
                "status": "SEAM_LEAK",
                "undischarged_preconditions": missing,
            }
            seams.append(entry)
            leaks.append(entry)
        else:
            seams.append(
                {
                    "from_step": s1.step_id,
                    "to_step": s2.step_id,
                    "verbal_from": s1.verbal_label,
                    "verbal_to": s2.verbal_label,
                    "check_kind": "syntactic_symbol_coverage",
                    "status": "SEAM_ALIGNED",
                    "undischarged_preconditions": [],
                }
            )
    return seams, leaks


def audit_dual_projection(
    src: FormalClaimSource,
    verbal: VerbalProjection,
) -> ProjectionAuditReport:
    """Audit a verbal projection against its shared formal source (`T1-20`).

    Distinguishes:
    - Proved benign compression (`used_in_proof=False` and `Eliminable` omitted),
      unverified omission (`Unread` -> `Verdict.WEI`), and load-bearing drops;
    - Quantifier prefix flips/weakening;
    - Normative/epistemic wall bleaching (`YAN`, `YUAN`, `WEN`, `YUN`);
    - Multi-step syntactic precondition-name coverage (`s2.pre ⊆ s1.post`);
      this check does not establish logical non-entailment or Lean `SeamLeak`;
    - Empirical confrontation attribution (`Ker(pi_lang)`, visible mismatch,
      `KER_PI_MODEL_DEFEAT_NO_TWIN`, and `KER_PI_MODEL_FIBER_COLLAPSE` with a
      structured `ModelTwinWitness`).

    All emitted decisions carry `EvidenceStanding.CALLER_DECLARED`; callers
    cannot self-upgrade to `VERIFIED` via `source_kind` strings alone.
    """
    expressed = set(verbal.expressed_premises)
    expressed_walls = set(verbal.expressed_walls)
    ledger: list[dict[str, Any]] = []
    findings: list[Finding] = []
    anchors: list[str] = []
    required: list[str] = ["projection.premises"]

    # 1. Premise-level ablation-aware loss classification.
    load_bearing_drops: list[str] = []
    unverified_drops: list[str] = []
    benign_drops: list[str] = []
    for entry in src.premises:
        is_expressed = entry.name in expressed
        is_proved_benign = (not entry.used_in_proof) and (
            entry.ablation_status in BENIGN_ABLATION
        )
        if is_expressed:
            status = "PRESERVED"
        elif is_proved_benign:
            status = "BENIGN_COMPRESSION"
            benign_drops.append(entry.name)
        elif entry.ablation_status == "Unread":
            status = "UNVERIFIED_OMISSION"
            unverified_drops.append(entry.name)
        else:
            status = "LOAD_BEARING_DROP"
            load_bearing_drops.append(entry.name)
        ledger.append(
            {
                "item_id": f"prem:{entry.name}",
                "role": entry.role,
                "ablation_status": entry.ablation_status,
                "status": status,
                "detail": entry.witness_note,
            }
        )

    if load_bearing_drops:
        anchors.append(VERBAL_SPLIT_LEAN_ANCHOR)
        findings.append(
            Finding(
                check_id="projection.premises",
                subject_id=src.formal_id,
                state=CheckState.CONTRADICTED,
                reason_code="LOAD_BEARING_PREMISE_DROPPED",
                witness={
                    "dropped_premises": load_bearing_drops,
                    "unverified_omissions": unverified_drops,
                    "benign_omissions": benign_drops,
                    "lean_anchor": VERBAL_SPLIT_LEAN_ANCHOR,
                },
                detail=f"Load-bearing premise(s) omitted in verbal projection: {load_bearing_drops}",
            )
        )
    elif unverified_drops:
        findings.append(
            Finding(
                check_id="projection.premises",
                subject_id=src.formal_id,
                state=CheckState.UNKNOWN,
                reason_code="UNREAD_PREMISE_OMITTED",
                witness={
                    "unread_omitted": unverified_drops,
                    "benign_omissions": benign_drops,
                },
                detail=(
                    "Omitted premise(s) marked Unread: ablate.rs defines Unread as "
                    "proof-body inspection or sealing not establishing eliminability."
                ),
            )
        )
    else:
        findings.append(
            Finding(
                check_id="projection.premises",
                subject_id=src.formal_id,
                state=CheckState.SATISFIED,
                reason_code="PREMISES_PRESERVED_OR_BENIGN",
                witness={"benign_omissions": benign_drops},
                detail="All load-bearing premises expressed; omitted items proved eliminable.",
            )
        )

    # 2. Quantifier prefix preservation.
    q_res = _check_quantifiers(src.quantifier_prefix, verbal.expressed_quantifiers)
    if q_res is not None:
        required.append("projection.quantifiers")
        ledger.append(q_res)
        if q_res["status"] == "QUANTIFIER_FLIP":
            if VERBAL_SPLIT_LEAN_ANCHOR not in anchors:
                anchors.append(VERBAL_SPLIT_LEAN_ANCHOR)
            findings.append(
                Finding(
                    check_id="projection.quantifiers",
                    subject_id=src.formal_id,
                    state=CheckState.CONTRADICTED,
                    reason_code="QUANTIFIER_PREFIX_MISMATCH",
                    witness={
                        "formal_quantifiers": list(src.quantifier_prefix),
                        "verbal_quantifiers": list(verbal.expressed_quantifiers),
                    },
                    detail=q_res["detail"],
                )
            )
        else:
            findings.append(
                Finding(
                    check_id="projection.quantifiers",
                    subject_id=src.formal_id,
                    state=CheckState.SATISFIED,
                    reason_code="QUANTIFIERS_PRESERVED",
                    detail=q_res["detail"],
                )
            )

    # 3. Wall preservation (YAN / YUAN / WEN / YUN).
    if src.walls:
        required.append("projection.walls")
        bleached_walls = [w for w in src.walls if w not in expressed_walls]
        for w in src.walls:
            ledger.append(
                {
                    "item_id": f"wall:{w}",
                    "role": "wall",
                    "status": "WALL_BLEACHED" if w in bleached_walls else "PRESERVED",
                    "detail": f"wall {w}",
                }
            )
        if bleached_walls:
            findings.append(
                Finding(
                    check_id="projection.walls",
                    subject_id=src.formal_id,
                    state=CheckState.CONTRADICTED,
                    reason_code="WALL_BLEACHED_IN_PROJECTION",
                    witness={"bleached_walls": bleached_walls, "formal_walls": list(src.walls)},
                    detail=f"Wall annotation(s) dropped in verbal projection: {bleached_walls}",
                )
            )
        else:
            findings.append(
                Finding(
                    check_id="projection.walls",
                    subject_id=src.formal_id,
                    state=CheckState.SATISFIED,
                    reason_code="WALLS_PRESERVED",
                    detail="All formal wall annotations preserved.",
                )
            )

    # 4. Multi-step discourse seam alignment.
    seam_findings, seam_leaks = _evaluate_seams(src.chain_steps)
    if len(src.chain_steps) >= 2:
        required.append("projection.seams")
        if seam_leaks:
            anchors.append(SEAM_LEAK_LEAN_ANCHOR)
            findings.append(
                Finding(
                    check_id="projection.seams",
                    subject_id=src.formal_id,
                    state=CheckState.CONTRADICTED,
                    reason_code="SEAM_LEAK_DETECTED",
                    witness={
                        "seam_leaks": seam_leaks,
                        "asserted_chain_valid": verbal.asserted_chain_valid,
                        "lean_anchor": SEAM_LEAK_LEAN_ANCHOR,
                    },
                    detail=f"{len(seam_leaks)} undischarged step seam(s) found.",
                )
            )
        else:
            findings.append(
                Finding(
                    check_id="projection.seams",
                    subject_id=src.formal_id,
                    state=CheckState.SATISFIED,
                    reason_code="SEAMS_ALIGNED",
                    detail="Every adjacent chain seam is discharged.",
                )
            )

    # 5. Two-projection empirical attribution (Ker(pi_lang) vs Ker(pi_model)).
    attribution = "NO_EMPIRICAL_CONFRONTATION"
    halt_verbal = False
    conf = src.confrontation
    if conf is not None:
        required.append("projection.attribution")
        if conf.real_holds:
            attribution = "CONSISTENT_PREFIX_ONLY"
            findings.append(
                Finding(
                    check_id="projection.attribution",
                    subject_id=src.formal_id,
                    state=CheckState.UNKNOWN,
                    reason_code="CONSISTENT_PREFIX_ONLY",
                    witness={"firewall1": FIREWALL1_TAG},
                    detail="Finite observations match so far; never certifies eternal validity.",
                )
            )
        elif not conf.observed_premises_hold:
            declared_names = {p.name for p in src.premises}
            unknown_failed = [p for p in conf.failed_premise_names if p not in declared_names]
            if unknown_failed:
                raise ValueError(
                    f"failed_premise_names not present in FormalClaimSource.premises: {unknown_failed}"
                )
            hidden_failed = [p for p in conf.failed_premise_names if p not in expressed]
            if hidden_failed:
                attribution = "KER_PI_LANG_HIDDEN_PREMISE"
                findings.append(
                    Finding(
                        check_id="projection.attribution",
                        subject_id=src.formal_id,
                        state=CheckState.CONTRADICTED,
                        reason_code="KER_PI_LANG_HIDDEN_PREMISE_FAILURE",
                        witness={
                            "failed_hidden_premises": hidden_failed,
                            "all_failed_premises": list(conf.failed_premise_names),
                        },
                        detail=f"Reality failed because hidden premise(s) failed: {hidden_failed}",
                    )
                )
            else:
                attribution = "VISIBLE_PREMISE_MISMATCH"
                findings.append(
                    Finding(
                        check_id="projection.attribution",
                        subject_id=src.formal_id,
                        state=CheckState.WITNESSED_GAP,
                        reason_code="VISIBLE_PREMISE_MISMATCH",
                        witness={"failed_premises": list(conf.failed_premise_names)},
                        detail="Reality failed on premise(s) already stated in the verbal claim.",
                    )
                )
        else:
            # All formal premises hold yet reality fails.
            # Emit KER_PI_MODEL_FIBER_COLLAPSE + halt_verbal_refinement=True ONLY
            # when a structured equal-model-image, opposite-outcome twin witness is given.
            if conf.model_twin_witness is not None:
                attribution = "KER_PI_MODEL_FIBER_COLLAPSE"
                halt_verbal = True
                anchors.append(MODEL_FIBER_LEAN_ANCHOR)
                findings.append(
                    Finding(
                        check_id="projection.attribution",
                        subject_id=src.formal_id,
                        state=CheckState.CONTRADICTED,
                        reason_code="KER_PI_MODEL_FIBER_COLLAPSE",
                        witness={
                            "halt_verbal_refinement": True,
                            "model_twin_witness": conf.model_twin_witness.to_dict(),
                            "lean_anchor": MODEL_FIBER_LEAN_ANCHOR,
                            "demand_type": "OBSERVABLE_INTERFACE_WIDENING",
                        },
                        detail=(
                            "All formal premises hold yet reality fails with a structured "
                            "equal-model-image, opposite-outcome twin witness; halt verbal "
                            "refinement and widen pi_model observables."
                        ),
                    )
                )
            else:
                attribution = "KER_PI_MODEL_DEFEAT_NO_TWIN"
                halt_verbal = False
                anchors.append(TWO_PROJECTION_DICHOTOMY_LEAN_ANCHOR)
                findings.append(
                    Finding(
                        check_id="projection.attribution",
                        subject_id=src.formal_id,
                        state=CheckState.CONTRADICTED,
                        reason_code="KER_PI_MODEL_DEFEAT_NO_TWIN",
                        witness={
                            "halt_verbal_refinement": False,
                            "model_twin_witness": None,
                            "lean_anchor": TWO_PROJECTION_DICHOTOMY_LEAN_ANCHOR,
                            "demand_type": "MODEL_SOUNDNESS_REVIEW",
                        },
                        detail=(
                            "Formal premises held while reality failed (twoProjectionAttributionDichotomy "
                            "refutes model-to-world soundness), without claiming a two-world equal-image "
                            "fiber collapse witness."
                        ),
                    )
                )

    decision = reduce_findings(
        findings,
        required,
        default_evidence=EvidenceStanding.CALLER_DECLARED,
        scope_note="forward_dual_projection_audit",
    )

    return ProjectionAuditReport(
        schema=SCHEMA_VERSION,
        formal_id=src.formal_id,
        mode="dual_projection_t1_20",
        loss_ledger=tuple(ledger),
        seam_findings=tuple(seam_findings),
        attribution=attribution,
        halt_verbal_refinement=halt_verbal,
        lean_anchors=tuple(anchors),
        findings=tuple(findings),
        decision=decision,
    )


def audit_checklist_baseline(
    src: FormalClaimSource,
    verbal: VerbalProjection,
) -> ProjectionAuditReport:
    """Fair rival baseline (`B0_checklist`): simple premise checklist + quantifier diff.

    Checks single-theorem formal premises against `expressed_premises` (no ablation
    filtering of `Unused`/`Eliminable` items) and checks quantifier prefix equality.
    Does **not** perform multi-step seam checking or `Ker(pi_model)` empirical attribution.
    """
    expressed = set(verbal.expressed_premises)
    ledger: list[dict[str, Any]] = []
    findings: list[Finding] = []
    required: list[str] = ["baseline.checklist"]

    missing_any: list[str] = []
    for entry in src.premises:
        if entry.name in expressed:
            status = "PRESERVED"
        else:
            status = "LOAD_BEARING_DROP"
            missing_any.append(entry.name)
        ledger.append(
            {
                "item_id": f"prem:{entry.name}",
                "role": entry.role,
                "ablation_status": entry.ablation_status,
                "status": status,
                "detail": "flat_checklist_no_ablation",
            }
        )

    if missing_any:
        findings.append(
            Finding(
                check_id="baseline.checklist",
                subject_id=src.formal_id,
                state=CheckState.CONTRADICTED,
                reason_code="CHECKLIST_PREMISE_MISSING",
                witness={"missing_premises": missing_any},
                detail=f"Checklist flagged missing binder(s)/premise(s): {missing_any}",
            )
        )
    else:
        findings.append(
            Finding(
                check_id="baseline.checklist",
                subject_id=src.formal_id,
                state=CheckState.SATISFIED,
                reason_code="CHECKLIST_COMPLETE",
                detail="All formal binders/premises present in verbal list.",
            )
        )

    q_res = _check_quantifiers(src.quantifier_prefix, verbal.expressed_quantifiers)
    if q_res is not None:
        required.append("baseline.quantifiers")
        ledger.append(q_res)
        if q_res["status"] == "QUANTIFIER_FLIP":
            findings.append(
                Finding(
                    check_id="baseline.quantifiers",
                    subject_id=src.formal_id,
                    state=CheckState.CONTRADICTED,
                    reason_code="QUANTIFIER_PREFIX_MISMATCH",
                    witness={
                        "formal_quantifiers": list(src.quantifier_prefix),
                        "verbal_quantifiers": list(verbal.expressed_quantifiers),
                    },
                    detail=q_res["detail"],
                )
            )
        else:
            findings.append(
                Finding(
                    check_id="baseline.quantifiers",
                    subject_id=src.formal_id,
                    state=CheckState.SATISFIED,
                    reason_code="QUANTIFIERS_PRESERVED",
                    detail=q_res["detail"],
                )
            )

    decision = reduce_findings(
        findings,
        required,
        default_evidence=EvidenceStanding.CALLER_DECLARED,
        scope_note="b0_checklist_baseline",
    )

    return ProjectionAuditReport(
        schema=SCHEMA_VERSION,
        formal_id=src.formal_id,
        mode="b0_checklist",
        loss_ledger=tuple(ledger),
        seam_findings=(),
        attribution="NOT_EVALUATED_BY_BASELINE",
        halt_verbal_refinement=False,
        lean_anchors=(),
        findings=tuple(findings),
        decision=decision,
    )


def from_wen_dong_json(
    dong_json: Mapping[str, Any],
    *,
    formal_id: str | None = None,
) -> FormalClaimSource:
    """Adapt live `wen_dong_shuo dong --json` output into a `FormalClaimSource`.

    Uses `ablation_summary` directly (real kernel rehearsal results from `daoli-wen-dong`)
    and `telescope.wall_bits` / `telescope.wall` so Mirror consumes `.gwen` analysis
    without duplicating the Rust kernel.
    """
    if not isinstance(dong_json, Mapping):
        raise ValueError("dong_json must be a mapping")
    if dong_json.get("schema") != "wen-dong-shuo/v1" or dong_json.get("mode") != "dong":
        raise ValueError("Expected schema='wen-dong-shuo/v1' and mode='dong'")
    tel = dong_json.get("telescope")
    if not isinstance(tel, Mapping):
        raise ValueError("dong_json missing 'telescope' object")

    law_name = str(tel.get("law") or "unnamed_law")
    fid = formal_id or law_name
    ablation_by_idx: dict[int, str] = {}
    for row in dong_json.get("ablation_summary", ()):
        if isinstance(row, Mapping) and isinstance(row.get("entry_idx"), int):
            status = str(row.get("status") or "HoleLeft")
            if status in VALID_ABLATION:
                ablation_by_idx[row["entry_idx"]] = status

    premises: list[PremiseEntry] = []
    for entry in tel.get("entries", ()):
        if not isinstance(entry, Mapping):
            continue
        idx = entry.get("index", len(premises))
        name = str(entry.get("name") or f"x{idx}")
        kind = str(entry.get("kind") or "设")
        unused = bool(entry.get("unused", False))
        role = "type_param" if kind == "物" else "premise"
        ab_status = ablation_by_idx.get(idx, "Unread")
        premises.append(
            PremiseEntry(
                name=name,
                role=role,
                used_in_proof=not unused,
                ablation_status=ab_status,
                witness_note=str(entry.get("ty_readable") or ""),
            )
        )

    wall_bits = tel.get("wall_bits", 0)
    walls: tuple[str, ...] = ()
    if isinstance(wall_bits, int) and not isinstance(wall_bits, bool) and wall_bits > 0:
        walls = _decode_wall_bits(wall_bits)
    else:
        raw_wall = str(tel.get("wall") or "").strip()
        if raw_wall and raw_wall not in ("理", "LI"):
            parts = [_normalize_wall(tok) for tok in raw_wall.split("+")]
            walls = tuple(p for p in parts if p)

    return FormalClaimSource(
        formal_id=fid,
        source_kind="wen_dong_json",
        premises=tuple(premises),
        conclusion=str(tel.get("conclusion_readable") or ""),
        walls=walls,
    )
