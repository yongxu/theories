"""True-direction Chinese semantic algebra and firewall enforcement.

Implements the stratified semantic expression algebra (S1 dynamics, S2 finite
empirical windows, S3 normative offers across Firewall 2, isolated U readings
across Firewall 4/reading import), taint lattice checks, polarity-aware
Firewall 2 verification, and genuine compositional reduction combinators
(causative, putative, noun-to-dynamics unfolding, bilinear distributive
cross-reference expansion, and fixed-point/universal reduplication).

Pure Python 3.11+ stdlib only; safe under ``python3 -B -O`` (zero ``assert``
statements, zero ``float`` literals).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any

OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"


class Stratum(str, Enum):
    """Epistemic stratification separating dynamics, finite logs, ethics, and reading."""

    S1 = "S1"
    S2 = "S2"
    S3 = "S3"
    U = "U"


_STRATUM_RANK: dict[Stratum, int] = {
    Stratum.S1: 1,
    Stratum.S2: 2,
    Stratum.S3: 3,
}


class FirewallError(ValueError):
    """Raised when an expression or taint composition violates a firewall boundary."""

    code: str
    detail: str

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


@dataclass(frozen=True, slots=True)
class Taint:
    """Stratified taint tracking epistemic stratum, normative offers, and effect vars."""

    stratum: Stratum
    offers: frozenset[str] = frozenset()
    eff_vars: frozenset[str] = frozenset()

    @classmethod
    def clean_s1(cls) -> Taint:
        """Return a clean S1 dynamical taint."""
        return cls(Stratum.S1, frozenset(), frozenset())

    @classmethod
    def s2(cls) -> Taint:
        """Return a finite-horizon empirical S2 taint."""
        return cls(Stratum.S2, frozenset(), frozenset())

    @classmethod
    def s3(cls, offer_id: str) -> Taint:
        """Return a Stratum S3 normative offer taint."""
        offers = frozenset((offer_id,)) if offer_id else frozenset()
        return cls(Stratum.S3, offers, frozenset())

    @classmethod
    def reading_u(cls) -> Taint:
        """Return an isolated U reading/quotation taint."""
        return cls(Stratum.U, frozenset(), frozenset())

    def le_taint(self, rhs: Taint) -> bool:
        """Partial order on taints: isolated U, linear S1 <= S2 <= S3, subset tags."""
        if self.stratum is Stratum.U or rhs.stratum is Stratum.U:
            return (
                self.stratum is Stratum.U
                and rhs.stratum is Stratum.U
                and self.offers <= rhs.offers
                and self.eff_vars <= rhs.eff_vars
            )
        return (
            _STRATUM_RANK[self.stratum] <= _STRATUM_RANK[rhs.stratum]
            and self.offers <= rhs.offers
            and self.eff_vars <= rhs.eff_vars
        )

    def join_checked(self, other: Taint) -> Taint:
        """Join two taints while enforcing U-isolation and offer promotion."""
        if (self.stratum is Stratum.U) != (other.stratum is Stratum.U):
            non_u = other.stratum.value if self.stratum is Stratum.U else self.stratum.value
            raise FirewallError(
                "E-READ-IMPORT",
                f"Cannot mix isolated reading stratum U with {non_u}",
            )
        offers = self.offers | other.offers
        eff_vars = self.eff_vars | other.eff_vars
        if self.stratum is Stratum.U:
            return Taint(Stratum.U, offers, eff_vars)
        joined_stratum = (
            self.stratum
            if _STRATUM_RANK[self.stratum] >= _STRATUM_RANK[other.stratum]
            else other.stratum
        )
        if joined_stratum is Stratum.S1 and offers:
            joined_stratum = Stratum.S2
        return Taint(joined_stratum, offers, eff_vars)

    def to_dict(self) -> dict[str, Any]:
        """Serialize taint to a JSON-compatible dictionary."""
        return {
            "stratum": self.stratum.value,
            "offers": sorted(self.offers),
            "eff_vars": sorted(self.eff_vars),
        }


class OperatorKind(str, Enum):
    """Core semantic algebra operators without decorative rhetorical shells."""

    CARRIER = "CARRIER"
    PRED = "PRED"
    REL = "REL"
    VERB_ACTION = "VERB_ACTION"
    OBSERVE = "OBSERVE"
    DO_INTERVENE = "DO_INTERVENE"
    PERSPECTIVE = "PERSPECTIVE"
    UNFOLD = "UNFOLD"
    REIFY = "REIFY"
    RESTRICT = "RESTRICT"
    PRODUCT = "PRODUCT"
    MEET = "MEET"
    QUOTIENT = "QUOTIENT"
    FIXPOINT = "FIXPOINT"
    QUANT = "QUANT"
    NOT = "NOT"
    AND = "AND"
    OR = "OR"
    IMPLIES = "IMPLIES"
    IFF = "IFF"
    DEF_EQ = "DEF_EQ"
    COMPARE = "COMPARE"
    FW1_WINDOW = "FW1_WINDOW"
    FW2_OFFER = "FW2_OFFER"
    META_QUOTE = "META_QUOTE"
    UNMAPPED_YET = "UNMAPPED_YET"


@dataclass(frozen=True, slots=True)
class SemExpr:
    """Immutable compositional semantic expression node with Firewall 2 invariant."""

    kind: OperatorKind
    label: str
    args: tuple[SemExpr, ...] = ()
    roles: tuple[tuple[str, SemExpr], ...] = ()
    taint: Taint = field(default_factory=Taint.clean_s1)
    meta: tuple[tuple[str, Any], ...] = ()
    lean_anchors: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if self.taint.stratum in (Stratum.S3, Stratum.U) and self.lean_anchors:
            raise FirewallError(
                "E-FW2-SMUGGLE",
                f"Stratum {self.taint.stratum.value} expression {self.label!r} "
                "cannot declare lean_anchors",
            )

    def to_dict(self) -> dict[str, Any]:
        """Serialize expression tree to a JSON-compatible dictionary."""
        return {
            "kind": self.kind.value,
            "label": self.label,
            "args": [arg.to_dict() for arg in self.args],
            "roles": {name: val.to_dict() for name, val in self.roles},
            "taint": self.taint.to_dict(),
            "meta": dict(self.meta),
            "lean_anchors": list(self.lean_anchors),
        }


def meta_dict(expr: SemExpr) -> dict[str, Any]:
    """Return metadata entries of ``expr`` as a dictionary."""
    return dict(expr.meta)


def role_dict(expr: SemExpr) -> dict[str, SemExpr]:
    """Return semantic role bindings of ``expr`` as a dictionary."""
    return dict(expr.roles)


def _join_all_taints(items: tuple[SemExpr, ...]) -> Taint:
    """Join taints across a non-empty or empty sequence of expressions."""
    if not items:
        return Taint.clean_s1()
    acc = items[0].taint
    for item in items[1:]:
        acc = acc.join_checked(item.taint)
    return acc


def _anchors_if_dynamical(taint: Taint, anchors: tuple[str, ...]) -> tuple[str, ...]:
    """Attach Lean anchors only within S1/S2; keep empty for S3/U per Firewall 2."""
    if taint.stratum in (Stratum.S1, Stratum.S2):
        return anchors
    return ()


def make_carrier(
    label: str,
    *,
    taint: Taint | None = None,
    meta: tuple[tuple[str, Any], ...] = (),
    lean_anchors: tuple[str, ...] = (),
) -> SemExpr:
    """Construct a carrier entity/domain node."""
    eff_taint = taint if taint is not None else Taint.clean_s1()
    return SemExpr(
        kind=OperatorKind.CARRIER,
        label=label,
        taint=eff_taint,
        meta=meta,
        lean_anchors=_anchors_if_dynamical(eff_taint, lean_anchors),
    )


def make_pred(
    label: str,
    *args: SemExpr,
    taint: Taint | None = None,
    meta: tuple[tuple[str, Any], ...] = (),
    lean_anchors: tuple[str, ...] = (),
) -> SemExpr:
    """Construct a predicate application node."""
    eff_taint = _join_all_taints(args)
    if taint is not None:
        eff_taint = eff_taint.join_checked(taint)
    return SemExpr(
        kind=OperatorKind.PRED,
        label=label,
        args=args,
        taint=eff_taint,
        meta=meta,
        lean_anchors=_anchors_if_dynamical(eff_taint, lean_anchors),
    )


def make_rel(
    label: str,
    *args: SemExpr,
    taint: Taint | None = None,
    meta: tuple[tuple[str, Any], ...] = (),
    lean_anchors: tuple[str, ...] = (),
) -> SemExpr:
    """Construct a relational edge/coupling node."""
    eff_taint = _join_all_taints(args)
    if taint is not None:
        eff_taint = eff_taint.join_checked(taint)
    return SemExpr(
        kind=OperatorKind.REL,
        label=label,
        args=args,
        taint=eff_taint,
        meta=meta,
        lean_anchors=_anchors_if_dynamical(eff_taint, lean_anchors),
    )


def make_not(inner: SemExpr, label: str = "not") -> SemExpr:
    """Construct logical negation preserving child taint."""
    return SemExpr(
        kind=OperatorKind.NOT,
        label=label,
        args=(inner,),
        roles=(("inner", inner),),
        taint=inner.taint,
    )


def make_implies(antecedent: SemExpr, consequent: SemExpr, label: str = "implies") -> SemExpr:
    """Construct implication ``antecedent -> consequent`` with joined taint."""
    joined = antecedent.taint.join_checked(consequent.taint)
    return SemExpr(
        kind=OperatorKind.IMPLIES,
        label=label,
        args=(antecedent, consequent),
        roles=(("antecedent", antecedent), ("consequent", consequent)),
        taint=joined,
    )


def make_and(conjuncts: tuple[SemExpr, ...], label: str = "and") -> SemExpr:
    """Construct n-ary conjunction with joined taint."""
    if not conjuncts:
        raise ValueError("make_and requires at least one conjunct")
    joined = _join_all_taints(conjuncts)
    return SemExpr(
        kind=OperatorKind.AND,
        label=label,
        args=conjuncts,
        taint=joined,
    )


def make_or(disjuncts: tuple[SemExpr, ...], label: str = "or") -> SemExpr:
    """Construct n-ary disjunction with joined taint."""
    if not disjuncts:
        raise ValueError("make_or requires at least one disjunct")
    joined = _join_all_taints(disjuncts)
    return SemExpr(
        kind=OperatorKind.OR,
        label=label,
        args=disjuncts,
        taint=joined,
    )


def make_fw1_window(
    expr: SemExpr,
    horizon: int,
    label: str = "fw1_window",
) -> SemExpr:
    """Wrap an expression inside a finite-horizon Firewall 1 observation window."""
    if horizon < 0:
        raise ValueError("FW1 horizon must be non-negative")
    joined = expr.taint.join_checked(Taint.s2())
    return SemExpr(
        kind=OperatorKind.FW1_WINDOW,
        label=label,
        args=(expr,),
        roles=(("observed", expr),),
        taint=joined,
        meta=(("horizon", horizon), ("overall_certification", OVERALL_CERTIFICATION)),
        lean_anchors=_anchors_if_dynamical(
            joined,
            ("Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",),
        ),
    )


def make_fw2_offer(offer_id: str, content: SemExpr, label: str | None = None) -> SemExpr:
    """Construct an explicit Stratum S3 normative offer node (zero lean_anchors)."""
    joined = content.taint.join_checked(Taint.s3(offer_id))
    return SemExpr(
        kind=OperatorKind.FW2_OFFER,
        label=label if label is not None else f"offer:{offer_id}",
        args=(content,),
        roles=(("offer_body", content),),
        taint=joined,
        meta=(("offer_id", offer_id), ("non_entails_boundary", True)),
        lean_anchors=(),
    )


def make_meta_quote(text: str, label: str | None = None) -> SemExpr:
    """Construct an isolated Stratum U quotation/reading node."""
    return SemExpr(
        kind=OperatorKind.META_QUOTE,
        label=label if label is not None else f"quote:{text}",
        taint=Taint.reading_u(),
        meta=(("quoted_text", text), ("isolated_reading", True)),
        lean_anchors=(),
    )


def make_unmapped(glyph: str, context_exprs: tuple[SemExpr, ...] = ()) -> SemExpr:
    """Represent an unknown glyph explicitly as UNMAPPED_YET (依然未知), never deadwood."""
    joined = _join_all_taints(context_exprs)
    return SemExpr(
        kind=OperatorKind.UNMAPPED_YET,
        label=glyph,
        args=context_exprs,
        taint=joined,
        meta=(("glyph", glyph), ("epistemic_status", "unmapped_yet")),
        lean_anchors=(),
    )


def make_causative(
    agent: SemExpr,
    target: SemExpr,
    effect: SemExpr,
    verb: str = "使",
) -> SemExpr:
    """Compile causative (使动) into an explicit DO_INTERVENE causal intervention."""
    joined = agent.taint.join_checked(target.taint).join_checked(effect.taint)
    return SemExpr(
        kind=OperatorKind.DO_INTERVENE,
        label=f"causative:{verb}",
        args=(agent, target, effect),
        roles=(("agent", agent), ("target", target), ("effect", effect)),
        taint=joined,
        meta=(
            ("transformation", "causative"),
            ("verb", verb),
            ("causal_pass_through", True),
        ),
        lean_anchors=_anchors_if_dynamical(
            joined,
            ("Becoming.mechanism_intervention_underdetermined",),
        ),
    )


def make_putative(
    agent: SemExpr,
    target: SemExpr,
    view_pred: SemExpr,
    verb: str = "以为",
) -> SemExpr:
    """Compile putative (意动) into PERSPECTIVE separating internal view from ground.

    Constructs both ``obs_agent(target) |= view_pred`` (agent-internal view)
    and ``target |= view_pred`` (objective ground) inside ``args`` while
    binding ``agent``, ``target``, and ``view`` in ``roles``.
    """
    obs_taint = agent.taint.join_checked(target.taint)
    joined = obs_taint.join_checked(view_pred.taint)
    ground_taint = target.taint.join_checked(view_pred.taint)

    internal_obs = SemExpr(
        kind=OperatorKind.OBSERVE,
        label=f"obs_{agent.label}",
        args=(agent, target),
        roles=(("observer", agent), ("observed", target)),
        taint=obs_taint,
        meta=(("epistemic_scope", "internal_view"),),
    )
    internal_claim = SemExpr(
        kind=OperatorKind.COMPARE,
        label="obs_entails",
        args=(internal_obs, view_pred),
        roles=(("lhs", internal_obs), ("rhs", view_pred)),
        taint=joined,
        meta=(("ground_binding", "internal_perspective"),),
    )
    ground_claim = SemExpr(
        kind=OperatorKind.COMPARE,
        label="ground_entails",
        args=(target, view_pred),
        roles=(("lhs", target), ("rhs", view_pred)),
        taint=ground_taint,
        meta=(("ground_binding", "objective_ground"),),
    )

    return SemExpr(
        kind=OperatorKind.PERSPECTIVE,
        label=f"putative:{verb}",
        args=(internal_claim, ground_claim),
        roles=(("agent", agent), ("target", target), ("view", view_pred)),
        taint=joined,
        meta=(
            ("transformation", "putative"),
            ("verb", verb),
            ("separates_view_from_ground", True),
        ),
        lean_anchors=_anchors_if_dynamical(
            joined,
            (
                "Becoming.Kernel.Modal.fiberDecode_exact_iff",
                "Becoming.Kernel.Diagonal.gap_unsaid",
            ),
        ),
    )


def make_noun_unfold(noun: SemExpr, subject: SemExpr) -> SemExpr:
    """Compile noun-to-dynamics (名动, e.g. 君君) into constitutive UNFOLD.

    Unfolds the noun's constitutive relational dynamics ``Dyn(noun)`` onto
    ``subject`` rather than tagging a surface part-of-speech switch.
    """
    joined = noun.taint.join_checked(subject.taint)
    constitutive_rel = SemExpr(
        kind=OperatorKind.REL,
        label=f"Dyn({noun.label})",
        args=(noun,),
        roles=(("norm_carrier", noun),),
        taint=noun.taint,
        meta=(("constitutive_dynamics", True),),
    )
    return SemExpr(
        kind=OperatorKind.UNFOLD,
        label=f"unfold:{noun.label}",
        args=(constitutive_rel, subject),
        roles=(("role_norm", noun), ("subject", subject)),
        taint=joined,
        meta=(
            ("transformation", "noun_unfold"),
            ("constitutive_dynamics", f"Dyn({noun.label})"),
        ),
        lean_anchors=_anchors_if_dynamical(
            joined,
            ("Becoming.Kernel.Modal.closed_iff_process_invariant",),
        ),
    )


def expand_dist_cross(
    subjects: tuple[SemExpr, ...],
    predicates: tuple[SemExpr, ...],
    negated: bool = False,
) -> SemExpr:
    """Algebraically expand 互文 into bilinear AND over every (subject, predicate) pair.

    Leaves zero ``DistCross`` tag node in the output tree. When ``negated`` is
    True, each ``(s, p)`` application is wrapped in ``OperatorKind.NOT`` and
    conjoined into ``OperatorKind.AND`` (e.g. 不以物喜，不以己悲).
    """
    if not subjects or not predicates:
        raise ValueError("expand_dist_cross requires non-empty subjects and predicates")

    clauses: list[SemExpr] = []
    for subj in subjects:
        for pred in predicates:
            pair_taint = subj.taint.join_checked(pred.taint)
            pair_expr = SemExpr(
                kind=OperatorKind.PRED,
                label=f"{pred.label}({subj.label})",
                args=(subj, pred),
                roles=(("subject", subj), ("predicate", pred)),
                taint=pair_taint,
                meta=(("expanded_from", "dist_cross"),),
            )
            if negated:
                clauses.append(make_not(pair_expr, label=f"not_{pair_expr.label}"))
            else:
                clauses.append(pair_expr)

    joined = _join_all_taints(tuple(clauses))
    return SemExpr(
        kind=OperatorKind.AND,
        label="dist_cross_expanded",
        args=tuple(clauses),
        taint=joined,
        meta=(
            ("transformation", "dist_cross_expanded"),
            ("bilinear_count", len(clauses)),
            ("negated", negated),
        ),
    )


def make_redup(base: SemExpr, mode: str) -> SemExpr:
    """Compile AA reduplication into FIXPOINT (gfp/lfp) or QUANT (forall)."""
    normalized = mode.strip().lower()
    if normalized in ("gfp", "lfp"):
        is_gfp = normalized == "gfp"
        anchor = (
            "Becoming.Kernel.Modal.gfp_fixed"
            if is_gfp
            else "Becoming.Kernel.Modal.lfp_fixed"
        )
        return SemExpr(
            kind=OperatorKind.FIXPOINT,
            label=f"{normalized}({base.label})",
            args=(base,),
            roles=(("generator", base),),
            taint=base.taint,
            meta=(
                ("transformation", "reduplication"),
                ("redup_mode", normalized),
                ("fixpoint_kind", "greatest" if is_gfp else "least"),
            ),
            lean_anchors=_anchors_if_dynamical(base.taint, (anchor,)),
        )
    if normalized in ("forall", "universal", "each"):
        return SemExpr(
            kind=OperatorKind.QUANT,
            label=f"forall({base.label})",
            args=(base,),
            roles=(("domain", base),),
            taint=base.taint,
            meta=(
                ("transformation", "reduplication"),
                ("redup_mode", "forall"),
                ("quantifier", "universal"),
            ),
            lean_anchors=_anchors_if_dynamical(
                base.taint,
                ("Becoming.Kernel.Modal.closed_iff_respects",),
            ),
        )
    raise ValueError(
        f"Unsupported reduplication mode {mode!r}; expected 'gfp', 'lfp', or 'forall'"
    )


def _is_dynamical_only(expr: SemExpr) -> bool:
    return expr.taint.stratum in (Stratum.S1, Stratum.S2) and not expr.taint.offers


def _is_normative_offer(expr: SemExpr) -> bool:
    return (
        expr.taint.stratum is Stratum.S3
        or bool(expr.taint.offers)
        or expr.kind is OperatorKind.FW2_OFFER
    )


def _extract_binary_sides(expr: SemExpr) -> tuple[SemExpr, SemExpr] | None:
    if len(expr.args) == 2:
        return expr.args[0], expr.args[1]
    roles = role_dict(expr)
    for lhs_key, rhs_key in (("antecedent", "consequent"), ("lhs", "rhs")):
        if lhs_key in roles and rhs_key in roles:
            return roles[lhs_key], roles[rhs_key]
    return None


def polarity_check_fw2(
    expr: SemExpr,
    neg_polarity: bool = False,
) -> tuple[bool, tuple[str, ...]]:
    """Verify Firewall 2 (律不推义) and U-isolation across ``expr`` with polarity tracking.

    - Positive ``[S1]/[S2] -> [S3]`` entailments fail with ``E-FW2-SMUGGLE``.
    - Negative meta-denials ``¬(S1 -> S3)`` are permitted.
    - Any ``[U]`` expression entering ``[S1]/[S2]`` (or mixing with non-``U``
      outside ``META_QUOTE``) fails with ``E-READ-IMPORT``.
    """
    errors: list[str] = []

    def walk(node: SemExpr, is_neg: bool) -> None:
        if node.taint.stratum in (Stratum.S3, Stratum.U) and node.lean_anchors:
            errors.append(
                f"E-FW2-SMUGGLE: {node.taint.stratum.value} node {node.label!r} carries lean_anchors"
            )
        if node.kind is OperatorKind.FW2_OFFER and node.lean_anchors:
            errors.append(
                f"E-FW2-SMUGGLE: FW2_OFFER node {node.label!r} carries lean_anchors"
            )

        children_seen: set[int] = set()
        ordered_children: list[SemExpr] = []
        for child in node.args:
            cid = id(child)
            if cid not in children_seen:
                children_seen.add(cid)
                ordered_children.append(child)
        for _, child in node.roles:
            cid = id(child)
            if cid not in children_seen:
                children_seen.add(cid)
                ordered_children.append(child)

        for child in ordered_children:
            if node.taint.stratum is not Stratum.U and child.taint.stratum is Stratum.U:
                errors.append(
                    f"E-READ-IMPORT: isolated reading [U] child {child.label!r} "
                    f"entered [{node.taint.stratum.value}] node {node.label!r}"
                )
            elif (
                node.taint.stratum is Stratum.U
                and node.kind is not OperatorKind.META_QUOTE
                and child.taint.stratum is not Stratum.U
            ):
                errors.append(
                    f"E-READ-IMPORT: non-U child {child.label!r} mixed into [U] node {node.label!r}"
                )
            if node.taint.stratum in (Stratum.S1, Stratum.S2) and _is_normative_offer(child):
                errors.append(
                    f"E-FW2-SMUGGLE: normative [S3] child {child.label!r} "
                    f"nested inside [{node.taint.stratum.value}] node {node.label!r}"
                )

        if node.kind is OperatorKind.NOT:
            for child in ordered_children:
                walk(child, not is_neg)
            return

        if node.kind is OperatorKind.IMPLIES:
            sides = _extract_binary_sides(node)
            if sides is not None:
                lhs, rhs = sides
                if not is_neg and _is_dynamical_only(lhs) and _is_normative_offer(rhs):
                    errors.append(
                        f"E-FW2-SMUGGLE: positive entailment [{lhs.taint.stratum.value}] "
                        f"-> [S3] forbidden by Firewall 2 (律不推义) at {node.label!r}"
                    )
                walk(lhs, not is_neg)
                walk(rhs, is_neg)
                return

        if node.kind is OperatorKind.IFF:
            sides = _extract_binary_sides(node)
            if sides is not None:
                lhs, rhs = sides
                if not is_neg and (
                    (_is_dynamical_only(lhs) and _is_normative_offer(rhs))
                    or (_is_dynamical_only(rhs) and _is_normative_offer(lhs))
                ):
                    errors.append(
                        f"E-FW2-SMUGGLE: positive biconditional between dynamics and [S3] "
                        f"forbidden by Firewall 2 at {node.label!r}"
                    )
                walk(lhs, is_neg)
                walk(rhs, is_neg)
                return

        if node.kind is OperatorKind.DEF_EQ:
            sides = _extract_binary_sides(node)
            if sides is not None:
                lhs, rhs = sides
                if not is_neg and (
                    (_is_dynamical_only(lhs) and _is_normative_offer(rhs))
                    or (_is_dynamical_only(rhs) and _is_normative_offer(lhs))
                ):
                    errors.append(
                        f"E-FW2-SMUGGLE: positive definitional equality between dynamics and [S3] "
                        f"forbidden by Firewall 2 at {node.label!r}"
                    )

        for child in ordered_children:
            walk(child, is_neg)

    walk(expr, neg_polarity)
    deduped = tuple(dict.fromkeys(errors))
    return (len(deduped) == 0, deduped)


__all__ = [
    "OVERALL_CERTIFICATION",
    "Stratum",
    "FirewallError",
    "Taint",
    "OperatorKind",
    "SemExpr",
    "meta_dict",
    "role_dict",
    "make_carrier",
    "make_pred",
    "make_rel",
    "make_not",
    "make_implies",
    "make_and",
    "make_or",
    "make_fw1_window",
    "make_fw2_offer",
    "make_meta_quote",
    "make_unmapped",
    "make_causative",
    "make_putative",
    "make_noun_unfold",
    "expand_dist_cross",
    "make_redup",
    "polarity_check_fw2",
]
