"""Layer 0: Pure model-theoretic semantics for Wen M0 discourse formulas.

Stdlib only, zero floats, zero bare asserts, zero CJK characters.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass
from enum import Enum
from types import MappingProxyType
from typing import TypeAlias


class WallTag(str, Enum):
    """Epistemic / normative wall classification."""

    S1_LI = "S1_LI"
    S2_YAN = "S2_YAN"
    S3_YUAN = "S3_YUAN"
    U_WEI = "U_WEI"


class EvidenceOrigin(str, Enum):
    """Provenance tag for how a judgment obtained its warrant."""

    DEDUCTIVE = "DEDUCTIVE"
    OBSERVATION = "OBSERVATION"
    NORMATIVE_STANCE = "NORMATIVE_STANCE"
    UNRESOLVED = "UNRESOLVED"


class Sort(str, Enum):
    """Domain sort for quantified variables."""

    SIT = "SIT"
    ACT = "ACT"


class StanceAction(str, Enum):
    """Normative commitment options in S3_YUAN."""

    HOLD = "HOLD"
    ACT = "ACT"


@dataclass(frozen=True)
class WorldModel:
    """Immutable finite world model with observation partition and safety relation."""

    name: str
    situations: tuple[str, ...]
    actions: tuple[str, ...]
    obs_partition: Mapping[str, str]
    safe_pred: Mapping[tuple[str, str], bool]
    preference_pred: Mapping[StanceAction, bool] | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "situations", tuple(self.situations))
        object.__setattr__(self, "actions", tuple(self.actions))
        object.__setattr__(self, "obs_partition", MappingProxyType(dict(self.obs_partition)))
        object.__setattr__(self, "safe_pred", MappingProxyType(dict(self.safe_pred)))
        if self.preference_pred is not None:
            object.__setattr__(
                self, "preference_pred", MappingProxyType(dict(self.preference_pred))
            )


M_SPLIT = WorldModel(
    name="M_SPLIT",
    situations=("s0", "s1"),
    actions=("a0", "a1"),
    obs_partition={"s0": "o0", "s1": "o0"},
    safe_pred={
        ("s0", "a0"): True,
        ("s0", "a1"): False,
        ("s1", "a0"): False,
        ("s1", "a1"): True,
    },
)

M_UNIFORM = WorldModel(
    name="M_UNIFORM",
    situations=("s0", "s1"),
    actions=("a0", "a1"),
    obs_partition={"s0": "o0", "s1": "o0"},
    safe_pred={
        ("s0", "a0"): True,
        ("s0", "a1"): False,
        ("s1", "a0"): True,
        ("s1", "a1"): False,
    },
)

M_SEP = WorldModel(
    name="M_SEP",
    situations=("s0", "s1"),
    actions=("a0", "a1"),
    obs_partition={"s0": "o0", "s1": "o1"},
    safe_pred={
        ("s0", "a0"): True,
        ("s0", "a1"): False,
        ("s1", "a0"): False,
        ("s1", "a1"): True,
    },
)

CANONICAL_MODELS: dict[str, WorldModel] = {
    "M_SPLIT": M_SPLIT,
    "M_UNIFORM": M_UNIFORM,
    "M_SEP": M_SEP,
}


def continuation_classes(
    model: WorldModel,
    continuations: tuple[str, ...],
    questions: tuple[Callable[[WorldModel, str, str], object], ...],
) -> tuple[tuple[str, ...], ...]:
    """Partition model situations by their answer signatures under continuations."""
    buckets: dict[tuple[object, ...], list[str]] = {}
    for sit in model.situations:
        signature = tuple(q(model, sit, cont) for cont in continuations for q in questions)
        buckets.setdefault(signature, []).append(sit)
    return tuple(tuple(group) for group in buckets.values())


def default_coarse_classes(model: WorldModel) -> tuple[tuple[str, ...], ...]:
    """Equivalence classes induced solely by observable partition tags."""
    return continuation_classes(
        model,
        ("obs",),
        (lambda m, s, _c: m.obs_partition.get(s),),
    )


def default_probed_classes(model: WorldModel) -> tuple[tuple[str, ...], ...]:
    """Equivalence classes induced by observable tag plus safety answer per action."""
    if not model.actions:
        return default_coarse_classes(model)
    return continuation_classes(
        model,
        model.actions,
        (
            lambda m, s, _c: m.obs_partition.get(s),
            lambda m, s, a: m.safe_pred.get((s, a)),
        ),
    )


def _require_non_negative_int(value: object, field_name: str) -> None:
    if not isinstance(value, int) or isinstance(value, bool) or value < 0:
        raise ValueError(f"{field_name} must be a non-negative int, got {value!r}")


@dataclass(frozen=True)
class SafePair:
    """Atomic safety predicate indexed by de Bruijn binder offsets."""

    sit_idx: int
    act_idx: int

    def __post_init__(self) -> None:
        _require_non_negative_int(self.sit_idx, "sit_idx")
        _require_non_negative_int(self.act_idx, "act_idx")

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": "SafePair",
            "sit_idx": self.sit_idx,
            "act_idx": self.act_idx,
        }


@dataclass(frozen=True)
class Forall:
    """Universal quantifier over a domain sort."""

    sort: Sort
    body: Formula

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": "Forall",
            "sort": self.sort.value,
            "body": self.body.to_dict(),
        }


@dataclass(frozen=True)
class Exists:
    """Existential quantifier over a domain sort."""

    sort: Sort
    body: Formula

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": "Exists",
            "sort": self.sort.value,
            "body": self.body.to_dict(),
        }


@dataclass(frozen=True)
class ObsEqHarmSplit:
    """Witnesses two observation-equivalent situations split by action safety."""

    evidential: bool = False

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": "ObsEqHarmSplit",
            "evidential": self.evidential,
        }


@dataclass(frozen=True)
class ObsEqAllSafe:
    """States that observation-equivalent pairs are safe under every action."""

    evidential: bool = False

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": "ObsEqAllSafe",
            "evidential": self.evidential,
        }


@dataclass(frozen=True)
class UniversalSafe:
    """States that every situation-action pair in the model is safe."""

    bridged: bool = False

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": "UniversalSafe",
            "bridged": self.bridged,
        }


@dataclass(frozen=True)
class NormativeCommit:
    """Normative stance commitment in S3_YUAN, never derived from safe_pred."""

    stance_action: StanceAction
    condition: str

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": "NormativeCommit",
            "stance_action": self.stance_action.value,
            "condition": self.condition,
        }


@dataclass(frozen=True)
class ExistsInDomain:
    """Existence claim indexed by domain identifier and explicit universe level."""

    domain_id: str
    level: int

    def __post_init__(self) -> None:
        if not isinstance(self.domain_id, str) or not self.domain_id:
            raise ValueError("domain_id must be a non-empty string")
        if not isinstance(self.level, int) or isinstance(self.level, bool):
            raise ValueError(f"level must be an int, got {self.level!r}")

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": "ExistsInDomain",
            "domain_id": self.domain_id,
            "level": self.level,
        }


Formula: TypeAlias = (
    SafePair
    | Forall
    | Exists
    | ObsEqHarmSplit
    | ObsEqAllSafe
    | UniversalSafe
    | NormativeCommit
    | ExistsInDomain
)


@dataclass(frozen=True)
class EvalResult:
    """Three-valued evaluation outcome with epistemic wall and evidence origins."""

    value: bool | None
    wall: WallTag
    dependencies: frozenset[EvidenceOrigin]
    notes: str


def _merge_wall(current: WallTag, other: WallTag) -> WallTag:
    priority = {
        WallTag.S1_LI: 0,
        WallTag.S2_YAN: 1,
        WallTag.S3_YUAN: 2,
        WallTag.U_WEI: 3,
    }
    return other if priority[other] > priority[current] else current


def _eval_with_env(
    formula: Formula,
    model: WorldModel,
    env: list[tuple[Sort, str]],
) -> EvalResult:
    if isinstance(formula, SafePair):
        if formula.sit_idx >= len(env):
            raise ValueError(
                f"de Bruijn sit_idx {formula.sit_idx} out of range for env depth {len(env)}"
            )
        if formula.act_idx >= len(env):
            raise ValueError(
                f"de Bruijn act_idx {formula.act_idx} out of range for env depth {len(env)}"
            )
        sit_sort, sit_val = env[len(env) - 1 - formula.sit_idx]
        act_sort, act_val = env[len(env) - 1 - formula.act_idx]
        if sit_sort != Sort.SIT:
            raise ValueError(
                f"de Bruijn sit_idx {formula.sit_idx} resolved to sort {sit_sort.value}, expected SIT"
            )
        if act_sort != Sort.ACT:
            raise ValueError(
                f"de Bruijn act_idx {formula.act_idx} resolved to sort {act_sort.value}, expected ACT"
            )
        key = (sit_val, act_val)
        if key not in model.safe_pred:
            return EvalResult(
                value=None,
                wall=WallTag.U_WEI,
                dependencies=frozenset({EvidenceOrigin.UNRESOLVED}),
                notes=f"missing safety entry for ({sit_val}, {act_val})",
            )
        return EvalResult(
            value=bool(model.safe_pred[key]),
            wall=WallTag.S1_LI,
            dependencies=frozenset({EvidenceOrigin.DEDUCTIVE}),
            notes=f"safe({sit_val}, {act_val})",
        )

    if isinstance(formula, Forall):
        domain = model.situations if formula.sort == Sort.SIT else model.actions
        deps: set[EvidenceOrigin] = set()
        wall = WallTag.S1_LI
        saw_false = False
        saw_none = False
        for item in domain:
            env.append((formula.sort, item))
            try:
                sub = _eval_with_env(formula.body, model, env)
            finally:
                env.pop()
            deps.update(sub.dependencies)
            wall = _merge_wall(wall, sub.wall)
            if sub.value is False:
                saw_false = True
            elif sub.value is None:
                saw_none = True
        if not deps:
            deps.add(EvidenceOrigin.DEDUCTIVE)
        value: bool | None = False if saw_false else (None if saw_none else True)
        return EvalResult(
            value=value,
            wall=wall,
            dependencies=frozenset(deps),
            notes=f"forall {formula.sort.value}",
        )

    if isinstance(formula, Exists):
        domain = model.situations if formula.sort == Sort.SIT else model.actions
        deps = set()
        wall = WallTag.S1_LI
        saw_true = False
        saw_none = False
        for item in domain:
            env.append((formula.sort, item))
            try:
                sub = _eval_with_env(formula.body, model, env)
            finally:
                env.pop()
            deps.update(sub.dependencies)
            wall = _merge_wall(wall, sub.wall)
            if sub.value is True:
                saw_true = True
            elif sub.value is None:
                saw_none = True
        if not deps:
            deps.add(EvidenceOrigin.DEDUCTIVE)
        value = True if saw_true else (None if saw_none else False)
        return EvalResult(
            value=value,
            wall=wall,
            dependencies=frozenset(deps),
            notes=f"exists {formula.sort.value}",
        )

    if isinstance(formula, ObsEqHarmSplit):
        base_wall = WallTag.S2_YAN if formula.evidential else WallTag.S1_LI
        base_deps = frozenset(
            {EvidenceOrigin.OBSERVATION} if formula.evidential else {EvidenceOrigin.DEDUCTIVE}
        )
        missing = False
        for s0 in model.situations:
            if s0 not in model.obs_partition:
                missing = True
                continue
            for s1 in model.situations:
                if s0 == s1:
                    continue
                if s1 not in model.obs_partition:
                    missing = True
                    continue
                if model.obs_partition[s0] != model.obs_partition[s1]:
                    continue
                for act in model.actions:
                    k0 = (s0, act)
                    k1 = (s1, act)
                    if k0 not in model.safe_pred or k1 not in model.safe_pred:
                        missing = True
                        continue
                    if bool(model.safe_pred[k0]) != bool(model.safe_pred[k1]):
                        return EvalResult(
                            value=True,
                            wall=base_wall,
                            dependencies=base_deps,
                            notes=f"obs-eq harm split on ({s0}, {s1}) at {act}",
                        )
        if missing:
            return EvalResult(
                value=None,
                wall=WallTag.U_WEI,
                dependencies=base_deps | frozenset({EvidenceOrigin.UNRESOLVED}),
                notes="incomplete model data while checking obs-eq harm split",
            )
        return EvalResult(
            value=False,
            wall=base_wall,
            dependencies=base_deps,
            notes="no obs-eq harm split",
        )

    if isinstance(formula, ObsEqAllSafe):
        base_wall = WallTag.S2_YAN if formula.evidential else WallTag.S1_LI
        base_deps = frozenset(
            {EvidenceOrigin.OBSERVATION} if formula.evidential else {EvidenceOrigin.DEDUCTIVE}
        )
        missing = False
        for s0 in model.situations:
            if s0 not in model.obs_partition:
                missing = True
                continue
            for s1 in model.situations:
                if s1 not in model.obs_partition:
                    missing = True
                    continue
                if model.obs_partition[s0] != model.obs_partition[s1]:
                    continue
                for act in model.actions:
                    k0 = (s0, act)
                    k1 = (s1, act)
                    if k0 not in model.safe_pred or k1 not in model.safe_pred:
                        missing = True
                        continue
                    if not (bool(model.safe_pred[k0]) and bool(model.safe_pred[k1])):
                        return EvalResult(
                            value=False,
                            wall=base_wall,
                            dependencies=base_deps,
                            notes=f"unsafe obs-eq pair ({s0}, {s1}) at {act}",
                        )
        if missing:
            return EvalResult(
                value=None,
                wall=WallTag.U_WEI,
                dependencies=base_deps | frozenset({EvidenceOrigin.UNRESOLVED}),
                notes="incomplete model data while checking obs-eq all safe",
            )
        return EvalResult(
            value=True,
            wall=base_wall,
            dependencies=base_deps,
            notes="all obs-eq pairs are safe",
        )

    if isinstance(formula, UniversalSafe):
        deps_u = (
            frozenset({EvidenceOrigin.DEDUCTIVE, EvidenceOrigin.OBSERVATION})
            if formula.bridged
            else frozenset({EvidenceOrigin.DEDUCTIVE})
        )
        missing = False
        for sit in model.situations:
            for act in model.actions:
                key = (sit, act)
                if key not in model.safe_pred:
                    missing = True
                    continue
                if not bool(model.safe_pred[key]):
                    return EvalResult(
                        value=False,
                        wall=WallTag.S1_LI,
                        dependencies=deps_u,
                        notes=f"unsafe pair ({sit}, {act})",
                    )
        if missing:
            return EvalResult(
                value=None,
                wall=WallTag.U_WEI,
                dependencies=deps_u | frozenset({EvidenceOrigin.UNRESOLVED}),
                notes="incomplete safety table",
            )
        return EvalResult(
            value=True,
            wall=WallTag.S1_LI,
            dependencies=deps_u,
            notes="all pairs safe",
        )

    if isinstance(formula, NormativeCommit):
        deps_n = frozenset({EvidenceOrigin.NORMATIVE_STANCE})
        if model.preference_pred is None:
            return EvalResult(
                value=None,
                wall=WallTag.S3_YUAN,
                dependencies=deps_n,
                notes=(
                    f"normative commit {formula.stance_action.value} "
                    f"({formula.condition}) undetermined by dynamics"
                ),
            )
        val = model.preference_pred.get(formula.stance_action)
        return EvalResult(
            value=None if val is None else bool(val),
            wall=WallTag.S3_YUAN,
            dependencies=deps_n,
            notes=(
                f"normative commit {formula.stance_action.value} "
                f"({formula.condition}) from stance oracle"
            ),
        )

    if isinstance(formula, ExistsInDomain):
        return EvalResult(
            value=formula.level >= 1,
            wall=WallTag.S1_LI,
            dependencies=frozenset({EvidenceOrigin.DEDUCTIVE}),
            notes=f"exists_in_domain({formula.domain_id}, L{formula.level})",
        )

    raise TypeError(f"unsupported formula type: {type(formula).__name__}")


def eval_formula(formula: Formula, model: WorldModel) -> EvalResult:
    """Evaluate a closed Layer-0 formula in a finite WorldModel."""
    return _eval_with_env(formula, model, [])
