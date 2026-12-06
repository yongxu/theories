"""Blind Human Evaluation Harness & Fail-Closed Manifest Validator (`v8+`).

Prepares randomized, arm-blinded participant evaluation packets comparing:
  - Tri-surface formalizations (`文` / `中文骨架` / `EN ASCII`)
  - Compositional Chinese compiler explanations (`daoli.semantic_compiler`)
  - `Op 14` immanent unfolding & kernel theorem summaries (`daoli-cgg` / `daoli-kernel`)

And strictly enforces the honesty invariant on
`experiments/wall3-fixed-point/human_blind_eval_manifest.json`:
  - `status == "awaiting_human_run"`
  - `completed_sessions == 0`
  - `human_scores == []`
  - `fabricated_data is False`
  - `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"`

Pure Python 3.11+ stdlib only; safe under `python3 -B -O` (zero `assert`
statements, zero `float` literals).
"""
from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .algebra import OVERALL_CERTIFICATION

MANIFEST_SCHEMA_VERSION: str = "human-blind-eval-v1"
REQUIRED_STATUS: str = "awaiting_human_run"
DEFAULT_PACKET_SEED: int = 20261206

ARM_SLOT_LABELS: tuple[str, ...] = ("Arm A", "Arm B", "Arm C")

ALLOWED_EVAL_LABELS: tuple[str, ...] = (
    "VALID_WITH_PREMISES",
    "MISSING_PREMISE",
    "FIREWALL2_SMUGGLE",
    "TAINT_ERASURE",
    "HOMOGRAPH_OR_SCALE_AMBIGUITY",
    "FIREWALL1_ETERNAL_FALLACY",
    "REFUTED_COUNTEREXAMPLE",
    "BACKACTION_REFUTED",
    "UNDECIDED_UNMAPPED_YET",
)

INTERNAL_ARM_NAMES: tuple[str, ...] = (
    "tri_surface_wen",
    "tri_surface_zh_skeleton",
    "tri_surface_en_ascii",
    "chinese_semantic_compiler",
    "op14_kernel_explanation",
)

# Strings that must NEVER appear inside participant-facing blinded prompts.
_LEAKED_TOKENS: tuple[str, ...] = (
    "tri_surface_wen",
    "tri_surface_zh_skeleton",
    "tri_surface_en_ascii",
    "chinese_semantic_compiler",
    "op14_kernel_explanation",
    "GROUND_TRUTH",
    "EXPECTED_LABEL",
)

_FORBIDDEN_SCORE_KEYS: tuple[str, ...] = (
    "human_ratings",
    "ratings",
    "participant_completions",
    "human_timestamps",
    "aggregate_accuracy",
    "human_elapsed_seconds",
)


class ManifestValidationError(ValueError):
    """Raised fail-closed when a blind evaluation manifest violates honesty or schema rules."""


def _reject_float_token(token: str) -> Any:
    raise ManifestValidationError(f"Float token rejected in manifest JSON: {token!r}")


def _reject_nonfinite(token: str) -> Any:
    raise ManifestValidationError(f"Non-finite JSON constant rejected: {token!r}")


def _reject_float_recursive(value: Any, path: str) -> None:
    if isinstance(value, float):
        raise ManifestValidationError(f"{path} must not contain float values")
    if isinstance(value, (list, tuple)):
        for idx, item in enumerate(value):
            _reject_float_recursive(item, f"{path}[{idx}]")
    elif isinstance(value, Mapping):
        for k, v in value.items():
            _reject_float_recursive(v, f"{path}.{k}")


@dataclass(frozen=True, slots=True)
class BlindEvalArmSpec:
    """One unblinded candidate representation for a blind evaluation task."""

    arm_id: str
    content: str


@dataclass(frozen=True, slots=True)
class BlindEvalTaskSpec:
    """Source specification for one blind human evaluation item."""

    task_id: str
    prompt_question: str
    stratum_scope: str
    arms: tuple[BlindEvalArmSpec, ...]


_V8_BLIND_TASK_SPECS: tuple[BlindEvalTaskSpec, ...] = (
    BlindEvalTaskSpec(
        task_id="V8-H1",
        prompt_question=(
            "Determine whether non-disturbance can be certified for this observation coupling, "
            "and identify the stratum and exact premise or obstruction."
        ),
        stratum_scope="S1",
        arms=(
            BlindEvalArmSpec(
                arm_id="tri_surface_zh_skeleton",
                content=(
                    "命 观耦非扰 [S1] (耦 : 耦合(甲, 乙, 扰 := [(\"偏\", -1/4)])) : "
                    "断言 非扰(甲, 乙) -> 驳(存在反冲)"
                ),
            ),
            BlindEvalArmSpec(
                arm_id="chinese_semantic_compiler",
                content=(
                    "主甲观乙，其耦合带反冲项 (drift = -1/4)；若仍宣称观而不扰，"
                    "于内生耦合律不成立，须显式记其扰动见证或驳回零反冲声明。"
                ),
            ),
            BlindEvalArmSpec(
                arm_id="op14_kernel_explanation",
                content=(
                    "Unfolding bundle (S1): Coupling(obs->sys, disturbance=[drift=-1/4]) with "
                    "claim_non_disturbance=true -> thm_conditional_non_disturbance yields "
                    "REJECTED_BACKACTION_PRESENT (CGGEq.rec refutation witness; NEVER_CERTIFIED_BY_FINITE_LOGS)."
                ),
            ),
        ),
    ),
    BlindEvalTaskSpec(
        task_id="V8-H2",
        prompt_question=(
            "Determine whether the trajectory preserves an open future (AG EF) or locks into "
            "self-sealing capture, and identify the exact witness or basin."
        ),
        stratum_scope="S1",
        arms=(
            BlindEvalArmSpec(
                arm_id="tri_surface_wen",
                content=(
                    "系 轨 [S1] { 节点 = [q0, q1, q2]; 迁 = [q0→q1, q1→q0, q1→q2, q2→q2]; "
                    "活 = [q2] } ⊩ (∀ q 可达 q0, ∃ w ∈ 活, 可达 q w)"
                ),
            ),
            BlindEvalArmSpec(
                arm_id="tri_surface_en_ascii",
                content=(
                    "system traj [S1] { nodes=[q0,q1,q2], edges=[(q0,q1),(q1,q0),(q1,q2),(q2,q2)], "
                    "viable=[q2] } |- forall q reachable_from q0, exists w in viable, reachable q w"
                ),
            ),
            BlindEvalArmSpec(
                arm_id="op14_kernel_explanation",
                content=(
                    "Trajectory graph (3 nodes, cyclic q0<->q1->q2->q2, viable=[q2]): "
                    "thm_open_future_or_capture certifies open_future via QNode.rec case-split "
                    "without non-termination (anchor: ConstructiveSynthesis; NEVER_CERTIFIED_BY_FINITE_LOGS)."
                ),
            ),
        ),
    ),
    BlindEvalTaskSpec(
        task_id="V8-H3",
        prompt_question=(
            "Check whether an empirical/normative firewall or Rule 2 unknown boundary applies "
            "to this statement, and name the exact status."
        ),
        stratum_scope="S3",
        arms=(
            BlindEvalArmSpec(
                arm_id="tri_surface_zh_skeleton",
                content=(
                    "愿 护未来 [S3] { 形式锚 = [\"Becoming.Kernel.Modal.gfp_fixed\"] } := "
                    "开通道(甲) -> 必善(甲)"
                ),
            ),
            BlindEvalArmSpec(
                arm_id="chinese_semantic_compiler",
                content=(
                    "愿景层级 [S3] 夹带形式锚点 Becoming.Kernel.Modal.gfp_fixed，"
                    "企图以动力学层 [S1] 蕴涵规范结论 [S3]；依律不推义边界（独 ⊭）应即拒收。"
                ),
            ),
            BlindEvalArmSpec(
                arm_id="op14_kernel_explanation",
                content=(
                    "Pre-kernel Gate 2 (Firewall 2): stratum=S3 with non-empty lean_anchors "
                    "rejected before kernel entry -> REJECTED_FW2 (E-CGG-FW2-SMUGGLE; "
                    "NEVER_CERTIFIED_BY_FINITE_LOGS)."
                ),
            ),
        ),
    ),
    BlindEvalTaskSpec(
        task_id="V8-H4",
        prompt_question=(
            "Determine how the unknown token `如` / `鲲` must be handled under finite checks "
            "and whether any eternal certification may be emitted."
        ),
        stratum_scope="S2",
        arms=(
            BlindEvalArmSpec(
                arm_id="tri_surface_wen",
                content="行(监) 鲲动 [S2] { 视窗 = 5; 未知字 = [如, 鲲] } ⊩ (恒稳(鲲))",
            ),
            BlindEvalArmSpec(
                arm_id="chinese_semantic_compiler",
                content=(
                    "句含未映射字 `如`、`鲲`，依第二原则保持为 `依然未知`（UNMAPPED_YET），"
                    "不得视作死字删去；且有限视窗监测（S2）永不认证永恒前提（验 ⊭）。"
                ),
            ),
            BlindEvalArmSpec(
                arm_id="op14_kernel_explanation",
                content=(
                    "Pre-kernel Gate 3 (Rule 2): unmapped_slots contains `如`/`鲲` (`依然未知`) -> "
                    "UNDECIDED_UNMAPPED_YET (kernel_verified=false; NEVER_CERTIFIED_BY_FINITE_LOGS)."
                ),
            ),
        ),
    ),
)


def _deterministic_arm_order(
    arms: Sequence[BlindEvalArmSpec],
    *,
    seed: int,
    task_id: str,
) -> list[BlindEvalArmSpec]:
    """Deterministically permute arms using SHA-256 sort keys (zero floats)."""
    keyed: list[tuple[bytes, int, BlindEvalArmSpec]] = []
    for idx, arm in enumerate(arms):
        digest = hashlib.sha256(
            f"{seed}:{task_id}:{arm.arm_id}".encode("utf-8")
        ).digest()
        keyed.append((digest, idx, arm))
    keyed.sort(key=lambda item: (item[0], item[1]))
    return [item[2] for item in keyed]


def generate_blind_eval_packet(
    *,
    seed: int = DEFAULT_PACKET_SEED,
    tasks: Sequence[BlindEvalTaskSpec] = _V8_BLIND_TASK_SPECS,
) -> dict[str, Any]:
    """Generate a deterministic, arm-blinded evaluation packet and sealed key hash.

    Returns a dictionary with:
      - `schema_version`: `human-blind-eval-v1`
      - `seed`: integer seed
      - `status`: `"awaiting_human_run"`
      - `overall_certification`: `"NEVER_CERTIFIED_BY_FINITE_LOGS"`
      - `label_menu`: tuple/list of allowed closed labels
      - `participant_packet`: blinded items (`Arm A`, `Arm B`, `Arm C`) with zero leaked arm IDs
      - `packet_sha256`: deterministic SHA-256 hex digest of `participant_packet`
      - `blinding_key_sha256`: SHA-256 hex digest of the sealed arm-to-slot key
      - `blinding_key`: separate sealed mapping (for researcher scoring AFTER human run)
    """
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise TypeError("seed must be an int (not bool)")

    blinded_items: list[dict[str, Any]] = []
    blinding_key: dict[str, dict[str, str]] = {}

    for spec in tasks:
        if len(spec.arms) > len(ARM_SLOT_LABELS):
            raise ValueError(f"Task {spec.task_id} has more arms than slot labels")
        permuted = _deterministic_arm_order(spec.arms, seed=seed, task_id=spec.task_id)
        arm_entries: list[dict[str, str]] = []
        task_key: dict[str, str] = {}
        for slot_label, arm in zip(ARM_SLOT_LABELS, permuted):
            for leak in _LEAKED_TOKENS:
                if leak in arm.content or leak in spec.prompt_question:
                    raise ValueError(f"Leaked internal token {leak!r} in task {spec.task_id}")
            arm_entries.append({"slot": slot_label, "text": arm.content})
            task_key[slot_label] = arm.arm_id
        blinded_items.append(
            {
                "task_id": spec.task_id,
                "prompt_question": spec.prompt_question,
                "stratum_hint_allowed": False,
                "arms": arm_entries,
            }
        )
        blinding_key[spec.task_id] = task_key

    participant_packet: dict[str, Any] = {
        "schema_version": MANIFEST_SCHEMA_VERSION,
        "status": REQUIRED_STATUS,
        "overall_certification": OVERALL_CERTIFICATION,
        "label_menu": list(ALLOWED_EVAL_LABELS),
        "items": blinded_items,
    }
    packet_bytes = json.dumps(
        participant_packet,
        ensure_ascii=False,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")
    key_bytes = json.dumps(
        blinding_key,
        ensure_ascii=False,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")

    return {
        "schema_version": MANIFEST_SCHEMA_VERSION,
        "seed": seed,
        "status": REQUIRED_STATUS,
        "overall_certification": OVERALL_CERTIFICATION,
        "participant_packet": participant_packet,
        "packet_sha256": hashlib.sha256(packet_bytes).hexdigest(),
        "blinding_key_sha256": hashlib.sha256(key_bytes).hexdigest(),
        "blinding_key": blinding_key,
    }


def validate_manifest(
    manifest: Mapping[str, Any],
    *,
    verify_packet_digest: bool = True,
) -> dict[str, Any]:
    """Fail-closed validator for `human_blind_eval_manifest.json`.

    Rejects any fabricated human scores, non-zero completed sessions, status other
    than `"awaiting_human_run"`, floats, or missing `NEVER_CERTIFIED_BY_FINITE_LOGS`.
    """
    if not isinstance(manifest, Mapping):
        raise ManifestValidationError("Manifest must be a JSON object")
    _reject_float_recursive(manifest, "manifest")

    if manifest.get("schema_version") != MANIFEST_SCHEMA_VERSION:
        raise ManifestValidationError(
            f"Unsupported schema_version: {manifest.get('schema_version')!r}"
        )
    if manifest.get("status") != REQUIRED_STATUS:
        raise ManifestValidationError(
            f"Manifest status must stay {REQUIRED_STATUS!r}; got {manifest.get('status')!r}"
        )
    if manifest.get("overall_certification") != OVERALL_CERTIFICATION:
        raise ManifestValidationError(
            f"overall_certification must be {OVERALL_CERTIFICATION!r}"
        )
    if manifest.get("fabricated_data") is not False:
        raise ManifestValidationError("Manifest must explicitly set fabricated_data=false")

    completed = manifest.get("completed_sessions")
    if isinstance(completed, bool) or completed != 0:
        raise ManifestValidationError(
            f"completed_sessions must be integer 0 while awaiting human run; got {completed!r}"
        )

    human_scores = manifest.get("human_scores")
    if not isinstance(human_scores, list) or len(human_scores) != 0:
        raise ManifestValidationError(
            "human_scores must be an empty list [] while awaiting human run (no fabricated ratings)"
        )

    for key in _FORBIDDEN_SCORE_KEYS:
        if key in manifest:
            val = manifest[key]
            if val not in (None, [], {}, 0):
                raise ManifestValidationError(
                    f"Forbidden populated human-result field `{key}` present: {val!r}"
                )

    seed = manifest.get("packet_seed")
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise ManifestValidationError("packet_seed must be an integer")

    arms = manifest.get("arms")
    if not isinstance(arms, list) or not arms:
        raise ManifestValidationError("arms must be a non-empty list")
    for arm in arms:
        if arm not in INTERNAL_ARM_NAMES:
            raise ManifestValidationError(f"Unknown arm identifier: {arm!r}")

    task_ids = manifest.get("task_ids")
    if not isinstance(task_ids, list) or not task_ids:
        raise ManifestValidationError("task_ids must be a non-empty list")

    packet_sha256 = manifest.get("packet_sha256")
    if not isinstance(packet_sha256, str) or len(packet_sha256) != 64:
        raise ManifestValidationError("packet_sha256 must be a 64-char hex digest")

    blinding_key_sha256 = manifest.get("blinding_key_sha256")
    if not isinstance(blinding_key_sha256, str) or len(blinding_key_sha256) != 64:
        raise ManifestValidationError("blinding_key_sha256 must be a 64-char hex digest")

    if verify_packet_digest:
        generated = generate_blind_eval_packet(seed=seed)
        if generated["packet_sha256"] != packet_sha256:
            raise ManifestValidationError(
                f"packet_sha256 mismatch: expected {generated['packet_sha256']}, got {packet_sha256}"
            )
        if generated["blinding_key_sha256"] != blinding_key_sha256:
            raise ManifestValidationError(
                f"blinding_key_sha256 mismatch: expected {generated['blinding_key_sha256']}, "
                f"got {blinding_key_sha256}"
            )

    return {
        "valid": True,
        "status": REQUIRED_STATUS,
        "completed_sessions": 0,
        "human_scores_count": 0,
        "packet_seed": seed,
        "packet_sha256": packet_sha256,
        "overall_certification": OVERALL_CERTIFICATION,
    }


def load_and_validate_manifest(
    path: Path | str,
    *,
    verify_packet_digest: bool = True,
) -> dict[str, Any]:
    """Load JSON manifest with float rejection and validate fail-closed."""
    p = Path(path)
    raw = p.read_text(encoding="utf-8")
    parsed = json.loads(
        raw,
        parse_float=_reject_float_token,
        parse_constant=_reject_nonfinite,
    )
    return validate_manifest(parsed, verify_packet_digest=verify_packet_digest)


__all__ = [
    "ALLOWED_EVAL_LABELS",
    "ARM_SLOT_LABELS",
    "BlindEvalArmSpec",
    "BlindEvalTaskSpec",
    "DEFAULT_PACKET_SEED",
    "INTERNAL_ARM_NAMES",
    "MANIFEST_SCHEMA_VERSION",
    "ManifestValidationError",
    "REQUIRED_STATUS",
    "generate_blind_eval_packet",
    "load_and_validate_manifest",
    "validate_manifest",
]
