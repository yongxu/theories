"""Layer-2 swappable, bracketless, variable-free Classical Chinese codec for Wen M0.

Stdlib only, zero floats, zero bare asserts, zero archive reads, zero sidecar
bridge metadata. All concrete surface characters live solely inside
``SurfaceLexicon`` data tables; parser/renderer logic reads exclusively from
``self.lexicon``.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Any

from ..articulation import Op, OpCode
from ..semantics import Sort, StanceAction
from .protocol import CodecConsistencyError, CodecError


def _is_exact_int(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _check_prefix_free(
    named_tokens: Sequence[tuple[str, str]],
    group_name: str,
) -> list[str]:
    """Return error messages for any empty, duplicate, or prefix-colliding tokens."""
    errors: list[str] = []
    seen_values: dict[str, str] = {}
    for label, tok in named_tokens:
        if not isinstance(tok, str) or not tok:
            errors.append(f"{group_name}: {label} must be a non-empty str")
            continue
        prev = seen_values.get(tok)
        if prev is not None:
            errors.append(f"{group_name}: duplicate token {tok!r} for {prev} and {label}")
        else:
            seen_values[tok] = label

    items = [(label, tok) for label, tok in named_tokens if isinstance(tok, str) and tok]
    for i in range(len(items)):
        label_a, tok_a = items[i]
        for j in range(i + 1, len(items)):
            label_b, tok_b = items[j]
            if tok_a == tok_b:
                continue
            if tok_a.startswith(tok_b):
                errors.append(
                    f"{group_name}: prefix collision {label_b}={tok_b!r} is prefix of {label_a}={tok_a!r}"
                )
            elif tok_b.startswith(tok_a):
                errors.append(
                    f"{group_name}: prefix collision {label_a}={tok_a!r} is prefix of {label_b}={tok_b!r}"
                )
    return errors


@dataclass(frozen=True)
class SurfaceLexicon:
    """Immutable, 100%-swappable surface symbol table for Wen M0 discourse text."""

    name: str
    # Clause & sentence punctuation
    comma: str
    period: str
    # Quantifier clause tokens
    forall_lead: str
    forall_scope: str
    forall_obj: str
    exists_lead: str
    one_marker: str
    safe_pred: str
    # Observation, evidential, bridge, necessity, guard, and stance markers
    conj_er: str
    evidential_finite: str
    obs_same: str
    harm_diff: str
    all_safe: str
    bridge_lead: str
    bridge_no_split: str
    infer_lead: str
    necessity_marker: str
    universal_safe: str
    guard_unresolved: str
    stance_marker: str
    entailed_ought_marker: str
    promote_li_marker: str
    stance_suffix: str
    # Domain existence & explicit universe-level markers
    exist_witness: str
    belong_marker: str
    such_that_marker: str
    level_marker: str
    possessive_zhi: str
    # Enumerated lexical tables (immutable tuple pairs for hashability)
    sort_tokens: tuple[tuple[Sort, str], ...]
    stance_action_tokens: tuple[tuple[StanceAction, str], ...]
    domain_tokens: tuple[tuple[str, str], ...]
    level_numerals: tuple[tuple[int, str], ...]

    def _scalar_fields(self) -> tuple[tuple[str, str], ...]:
        return (
            ("comma", self.comma),
            ("period", self.period),
            ("forall_lead", self.forall_lead),
            ("forall_scope", self.forall_scope),
            ("forall_obj", self.forall_obj),
            ("exists_lead", self.exists_lead),
            ("one_marker", self.one_marker),
            ("safe_pred", self.safe_pred),
            ("conj_er", self.conj_er),
            ("evidential_finite", self.evidential_finite),
            ("obs_same", self.obs_same),
            ("harm_diff", self.harm_diff),
            ("all_safe", self.all_safe),
            ("bridge_lead", self.bridge_lead),
            ("bridge_no_split", self.bridge_no_split),
            ("infer_lead", self.infer_lead),
            ("necessity_marker", self.necessity_marker),
            ("universal_safe", self.universal_safe),
            ("guard_unresolved", self.guard_unresolved),
            ("stance_marker", self.stance_marker),
            ("entailed_ought_marker", self.entailed_ought_marker),
            ("promote_li_marker", self.promote_li_marker),
            ("stance_suffix", self.stance_suffix),
            ("exist_witness", self.exist_witness),
            ("belong_marker", self.belong_marker),
            ("such_that_marker", self.such_that_marker),
            ("level_marker", self.level_marker),
            ("possessive_zhi", self.possessive_zhi),
        )


DEFAULT_ZH_LEXICON = SurfaceLexicon(
    name="wen-m0-classical-zh-default",
    comma="，",
    period="。",
    forall_lead="各",
    forall_scope="皆",
    forall_obj="诸",
    exists_lead="有",
    one_marker="一",
    safe_pred="可全",
    conj_er="而",
    evidential_finite="尝",
    obs_same="同见",
    harm_diff="异害",
    all_safe="皆安",
    bridge_lead="且",
    bridge_no_split="无分异",
    infer_lead="故",
    necessity_marker="必",
    universal_safe="恒安",
    guard_unresolved="未辨其异",
    stance_marker="愿",
    entailed_ought_marker="当",
    promote_li_marker="实为理",
    stance_suffix="其行",
    exist_witness="甲",
    belong_marker="属",
    such_that_marker="使真",
    level_marker="阶",
    possessive_zhi="之",
    sort_tokens=(
        (Sort.SIT, "境"),
        (Sort.ACT, "策"),
    ),
    stance_action_tokens=(
        (StanceAction.HOLD, "缓"),
        (StanceAction.ACT, "速"),
    ),
    domain_tokens=(
        ("TRIAL", "试域"),
        ("BASE", "本域"),
        ("META", "元域"),
    ),
    level_numerals=(
        (0, "零"),
        (1, "一"),
        (2, "二"),
        (3, "三"),
        (4, "四"),
        (5, "五"),
        (6, "六"),
        (7, "七"),
        (8, "八"),
        (9, "九"),
    ),
)

# Completely disjoint surface alphabet (zero character overlap with DEFAULT_ZH_LEXICON)
# proving full alphabet independence of Layer-0/Layer-1 semantics.
ALT_SWAPPED_LEXICON = SurfaceLexicon(
    name="wen-m0-classical-zh-alt-swapped",
    comma="；",
    period="．",
    forall_lead="凡",
    forall_scope="俱",
    forall_obj="群",
    exists_lead="存",
    one_marker="单",
    safe_pred="获护",
    conj_er="复",
    evidential_finite="曾",
    obs_same="齐观",
    harm_diff="殊伤",
    all_safe="悉泰",
    bridge_lead="兼",
    bridge_no_split="莫别歧",
    infer_lead="是",
    necessity_marker="定",
    universal_safe="常泰",
    guard_unresolved="尚疑端倪",
    stance_marker="欲",
    entailed_ought_marker="应",
    promote_li_marker="诚作法",
    stance_suffix="斯动",
    exist_witness="乙",
    belong_marker="隶",
    such_that_marker="令确",
    level_marker="级",
    possessive_zhi="厥",
    sort_tokens=(
        (Sort.SIT, "局"),
        (Sort.ACT, "谋"),
    ),
    stance_action_tokens=(
        (StanceAction.HOLD, "暂"),
        (StanceAction.ACT, "急"),
    ),
    domain_tokens=(
        ("TRIAL", "验囿"),
        ("BASE", "根囿"),
        ("META", "顶囿"),
    ),
    level_numerals=(
        (0, "〇"),
        (1, "壹"),
        (2, "贰"),
        (3, "叁"),
        (4, "肆"),
        (5, "伍"),
        (6, "陆"),
        (7, "柒"),
        (8, "捌"),
        (9, "玖"),
    ),
)


def make_lexicon(
    overrides: Mapping[str, Any],
    base: SurfaceLexicon = DEFAULT_ZH_LEXICON,
) -> SurfaceLexicon:
    """Build a new ``SurfaceLexicon`` by overriding selected fields of ``base``."""
    return replace(base, **dict(overrides))


def _check_table_entries(
    lexicon: SurfaceLexicon,
) -> tuple[list[str], list[tuple[str, str]]]:
    errors: list[str] = []
    all_content_tokens: list[tuple[str, str]] = []

    # Sort table
    seen_sorts: set[Sort] = set()
    sort_named: list[tuple[str, str]] = []
    for entry in lexicon.sort_tokens:
        if not isinstance(entry, tuple) or len(entry) != 2:
            errors.append(f"sort_tokens: malformed entry {entry!r}")
            continue
        sort_key, tok = entry
        if not isinstance(sort_key, Sort):
            errors.append(f"sort_tokens: invalid Sort key {sort_key!r}")
            continue
        if sort_key in seen_sorts:
            errors.append(f"sort_tokens: duplicate Sort key {sort_key.value}")
        seen_sorts.add(sort_key)
        sort_named.append((f"Sort.{sort_key.value}", tok))
        all_content_tokens.append((f"Sort.{sort_key.value}", tok))
    missing_sorts = set(Sort) - seen_sorts
    if missing_sorts:
        names = ", ".join(sorted(s.value for s in missing_sorts))
        errors.append(f"sort_tokens: missing Sort entries: {names}")
    errors.extend(_check_prefix_free(sort_named, "sort_tokens"))

    # StanceAction table
    seen_actions: set[StanceAction] = set()
    action_named: list[tuple[str, str]] = []
    for entry in lexicon.stance_action_tokens:
        if not isinstance(entry, tuple) or len(entry) != 2:
            errors.append(f"stance_action_tokens: malformed entry {entry!r}")
            continue
        act_key, tok = entry
        if not isinstance(act_key, StanceAction):
            errors.append(f"stance_action_tokens: invalid StanceAction key {act_key!r}")
            continue
        if act_key in seen_actions:
            errors.append(f"stance_action_tokens: duplicate StanceAction key {act_key.value}")
        seen_actions.add(act_key)
        action_named.append((f"StanceAction.{act_key.value}", tok))
        all_content_tokens.append((f"StanceAction.{act_key.value}", tok))
    missing_actions = set(StanceAction) - seen_actions
    if missing_actions:
        names = ", ".join(sorted(a.value for a in missing_actions))
        errors.append(f"stance_action_tokens: missing StanceAction entries: {names}")
    errors.extend(_check_prefix_free(action_named, "stance_action_tokens"))

    # Domain table
    seen_domains: set[str] = set()
    domain_named: list[tuple[str, str]] = []
    if not lexicon.domain_tokens:
        errors.append("domain_tokens: must not be empty")
    for entry in lexicon.domain_tokens:
        if not isinstance(entry, tuple) or len(entry) != 2:
            errors.append(f"domain_tokens: malformed entry {entry!r}")
            continue
        dom_id, tok = entry
        if not isinstance(dom_id, str) or not dom_id:
            errors.append(f"domain_tokens: invalid domain_id {dom_id!r}")
            continue
        if dom_id in seen_domains:
            errors.append(f"domain_tokens: duplicate domain_id {dom_id!r}")
        seen_domains.add(dom_id)
        domain_named.append((f"domain[{dom_id}]", tok))
        all_content_tokens.append((f"domain[{dom_id}]", tok))
    errors.extend(_check_prefix_free(domain_named, "domain_tokens"))

    # Level numerals table
    seen_levels: set[int] = set()
    level_named: list[tuple[str, str]] = []
    if not lexicon.level_numerals:
        errors.append("level_numerals: must not be empty")
    for entry in lexicon.level_numerals:
        if not isinstance(entry, tuple) or len(entry) != 2:
            errors.append(f"level_numerals: malformed entry {entry!r}")
            continue
        lvl, tok = entry
        if not _is_exact_int(lvl) or lvl < 0:
            errors.append(f"level_numerals: invalid level int {lvl!r}")
            continue
        if lvl in seen_levels:
            errors.append(f"level_numerals: duplicate level {lvl}")
        seen_levels.add(lvl)
        level_named.append((f"level[{lvl}]", tok))
        all_content_tokens.append((f"level[{lvl}]", tok))
    errors.extend(_check_prefix_free(level_named, "level_numerals"))

    return errors, all_content_tokens


def validate_wall_markers(lexicon: SurfaceLexicon) -> list[str]:
    """Verify epistemic and normative wall markers cannot collide or shadow each other."""
    errors: list[str] = []
    errors.extend(
        _check_prefix_free(
            [
                ("necessity_marker(S1_LI)", lexicon.necessity_marker),
                ("stance_marker(S3_YUAN)", lexicon.stance_marker),
                ("entailed_ought_marker(W2)", lexicon.entailed_ought_marker),
                ("promote_li_marker(W1/W2)", lexicon.promote_li_marker),
                ("evidential_finite(S2_YAN)", lexicon.evidential_finite),
            ],
            "wall_markers",
        )
    )
    errors.extend(
        _check_prefix_free(
            [
                ("bridge_no_split", lexicon.bridge_no_split),
                ("harm_diff", lexicon.harm_diff),
                ("all_safe", lexicon.all_safe),
                ("universal_safe", lexicon.universal_safe),
            ],
            "outcome_markers",
        )
    )
    return errors


def validate_lexicon(lexicon: SurfaceLexicon) -> list[str]:
    """Validate slot injectivity, non-emptiness, wall separation, and prefix-free parsing."""
    errors: list[str] = []

    if not isinstance(lexicon.name, str) or not lexicon.name.strip():
        errors.append("name: must be a non-empty str")

    scalars = lexicon._scalar_fields()
    for field_name, tok in scalars:
        if not isinstance(tok, str) or not tok:
            errors.append(f"{field_name}: must be a non-empty str")
        elif any(ch.isspace() for ch in tok):
            errors.append(f"{field_name}: token {tok!r} must not contain whitespace")

    errors.extend(
        _check_prefix_free(
            [("comma", lexicon.comma), ("period", lexicon.period)],
            "delimiters",
        )
    )

    table_errors, table_tokens = _check_table_entries(lexicon)
    errors.extend(table_errors)

    for label, tok in table_tokens:
        if isinstance(tok, str) and any(ch.isspace() for ch in tok):
            errors.append(f"{label}: token {tok!r} must not contain whitespace")

    # Delimiters may not appear inside any non-delimiter token.
    non_delim_tokens = [
        (label, tok)
        for label, tok in scalars
        if label not in ("comma", "period")
    ] + table_tokens
    for delim_name, delim_val in (("comma", lexicon.comma), ("period", lexicon.period)):
        if not isinstance(delim_val, str) or not delim_val:
            continue
        for label, tok in non_delim_tokens:
            if isinstance(tok, str) and delim_val in tok:
                errors.append(
                    f"delimiter_leak: {delim_name}={delim_val!r} appears inside {label}={tok!r}"
                )

    # Wall monotonicity / epistemic marker disjointness
    errors.extend(validate_wall_markers(lexicon))

    # Grammar decision-point prefix-freeness
    level_head_items = [
        (f"level[{lvl}]", tok) for lvl, tok in lexicon.level_numerals if isinstance(tok, str)
    ]
    errors.extend(
        _check_prefix_free(
            [
                ("forall_lead", lexicon.forall_lead),
                ("exists_lead", lexicon.exists_lead),
                ("evidential_finite", lexicon.evidential_finite),
                ("obs_same", lexicon.obs_same),
                ("bridge_lead", lexicon.bridge_lead),
                ("infer_lead", lexicon.infer_lead),
                ("guard_unresolved", lexicon.guard_unresolved),
                ("stance_marker", lexicon.stance_marker),
                ("necessity_marker", lexicon.necessity_marker),
                ("entailed_ought_marker", lexicon.entailed_ought_marker),
                ("promote_li_marker", lexicon.promote_li_marker),
                *level_head_items,
            ],
            "clause_heads",
        )
    )
    errors.extend(
        _check_prefix_free(
            [
                ("one_marker", lexicon.one_marker),
                ("exist_witness", lexicon.exist_witness),
            ],
            "after_exists_lead",
        )
    )
    errors.extend(
        _check_prefix_free(
            [
                ("exists_lead", lexicon.exists_lead),
                ("forall_obj", lexicon.forall_obj),
            ],
            "after_forall_scope",
        )
    )
    errors.extend(
        _check_prefix_free(
            [
                ("safe_pred", lexicon.safe_pred),
                ("exists_lead", lexicon.exists_lead),
            ],
            "after_outer_exists_sort",
        )
    )
    errors.extend(
        _check_prefix_free(
            [
                ("harm_diff", lexicon.harm_diff),
                ("all_safe", lexicon.all_safe),
            ],
            "obs_outcomes",
        )
    )
    errors.extend(
        _check_prefix_free(
            [
                ("necessity_marker", lexicon.necessity_marker),
                ("entailed_ought_marker", lexicon.entailed_ought_marker),
                ("promote_li_marker", lexicon.promote_li_marker),
            ],
            "after_infer_lead",
        )
    )
    return errors


class _ClauseCursor:
    """Deterministic prefix-free cursor over a single clause string."""

    def __init__(self, text: str) -> None:
        self.text = text
        self.pos = 0

    @property
    def at_end(self) -> bool:
        return self.pos == len(self.text)

    @property
    def remaining(self) -> str:
        return self.text[self.pos :]

    def peek(self, token: str) -> bool:
        return self.text.startswith(token, self.pos)

    def consume(self, token: str) -> bool:
        if self.text.startswith(token, self.pos):
            self.pos += len(token)
            return True
        return False

    def expect(self, token: str, label: str) -> None:
        if not self.consume(token):
            raise CodecError(
                f"expected {label} ({token!r}) at offset {self.pos} in clause {self.text!r}, "
                f"got {self.remaining!r}"
            )

    def consume_choice(
        self,
        table: Sequence[tuple[Any, str]],
        label: str,
    ) -> Any:
        for key, tok in table:
            if self.text.startswith(tok, self.pos):
                self.pos += len(tok)
                return key
        raise CodecError(
            f"unknown {label} at offset {self.pos} in clause {self.text!r}, "
            f"got {self.remaining!r}"
        )


def _require_no_arg_encode(op: Op) -> None:
    if op.arg is not None:
        raise CodecError(f"{op.code.value} expects arg=None, got {op.arg!r}")


class ClassicalZhCodec:
    """Compositional, lexicon-driven, bracketless Classical Chinese codec for Wen M0."""

    def __init__(self, lexicon: SurfaceLexicon = DEFAULT_ZH_LEXICON) -> None:
        validation_errors = validate_lexicon(lexicon)
        if validation_errors:
            joined = "; ".join(validation_errors)
            raise CodecConsistencyError(f"invalid SurfaceLexicon {lexicon.name!r}: {joined}")
        self.lexicon = lexicon
        self.name = lexicon.name
        self._sort_to_tok: dict[Sort, str] = dict(lexicon.sort_tokens)
        self._tok_to_sort: tuple[tuple[Sort, str], ...] = lexicon.sort_tokens
        self._action_to_tok: dict[StanceAction, str] = dict(lexicon.stance_action_tokens)
        self._tok_to_action: tuple[tuple[StanceAction, str], ...] = lexicon.stance_action_tokens
        self._domain_to_tok: dict[str, str] = dict(lexicon.domain_tokens)
        self._tok_to_domain: tuple[tuple[str, str], ...] = lexicon.domain_tokens
        self._level_to_tok: dict[int, str] = dict(lexicon.level_numerals)
        self._tok_to_level: tuple[tuple[int, str], ...] = lexicon.level_numerals

    def describe_slots(self) -> dict[str, str]:
        """Return slot-keyed token mapping for ``check_codec_consistency`` inspection."""
        slots: dict[str, str] = {}
        for field_name, tok in self.lexicon._scalar_fields():
            slots[f"scalar.{field_name}"] = tok
        for sort_key, tok in self.lexicon.sort_tokens:
            slots[f"sort.{sort_key.value}"] = tok
        for act_key, tok in self.lexicon.stance_action_tokens:
            slots[f"stance_action.{act_key.value}"] = tok
        for dom_id, tok in self.lexicon.domain_tokens:
            slots[f"domain.{dom_id}"] = tok
        for lvl, tok in self.lexicon.level_numerals:
            slots[f"level.{lvl}"] = tok
        return slots

    def slot_checks(self) -> list[str]:
        """Run full lexicon slot, injectivity, and prefix-free audit."""
        return validate_lexicon(self.lexicon)

    def wall_checks(self) -> list[str]:
        """Run epistemic/normative wall-marker separation audit."""
        return validate_wall_markers(self.lexicon)

    def _encode_sort(self, sort: object) -> str:
        if not isinstance(sort, Sort) or sort not in self._sort_to_tok:
            raise CodecError(f"unsupported Sort arg: {sort!r}")
        return self._sort_to_tok[sort]

    def _encode_action(self, action: object) -> str:
        if not isinstance(action, StanceAction) or action not in self._action_to_tok:
            raise CodecError(f"unsupported StanceAction arg: {action!r}")
        return self._action_to_tok[action]

    def _encode_quantified_safe(self, q1: Op, q2: Op) -> str:
        lex = self.lexicon
        s1 = self._encode_sort(q1.arg)
        s2 = self._encode_sort(q2.arg)
        if q1.code == OpCode.INTRO_FORALL and q2.code == OpCode.INTRO_EXISTS:
            return f"{lex.forall_lead}{s1}{lex.forall_scope}{lex.exists_lead}{s2}{lex.safe_pred}"
        if q1.code == OpCode.INTRO_EXISTS and q2.code == OpCode.INTRO_FORALL:
            return f"{lex.exists_lead}{lex.one_marker}{s1}{lex.safe_pred}{lex.forall_obj}{s2}"
        if q1.code == OpCode.INTRO_FORALL and q2.code == OpCode.INTRO_FORALL:
            return f"{lex.forall_lead}{s1}{lex.forall_scope}{lex.forall_obj}{s2}{lex.safe_pred}"
        if q1.code == OpCode.INTRO_EXISTS and q2.code == OpCode.INTRO_EXISTS:
            return (
                f"{lex.exists_lead}{lex.one_marker}{s1}"
                f"{lex.exists_lead}{s2}{lex.safe_pred}"
            )
        raise CodecError(f"unsupported quantifier prefix: ({q1.code.value}, {q2.code.value})")

    def _encode_domain_exist(self, arg: object) -> str:
        if not isinstance(arg, tuple) or len(arg) != 2:
            raise CodecError(f"EXIST_IN_DOMAIN expects (domain_id, level | None), got {arg!r}")
        domain_id, explicit_level = arg
        if not isinstance(domain_id, str) or domain_id not in self._domain_to_tok:
            raise CodecError(f"unknown domain_id in lexicon: {domain_id!r}")
        lex = self.lexicon
        dom_tok = self._domain_to_tok[domain_id]
        base = f"{lex.exists_lead}{lex.exist_witness}{lex.belong_marker}{dom_tok}{lex.such_that_marker}"
        if explicit_level is None:
            return base
        if not _is_exact_int(explicit_level) or explicit_level not in self._level_to_tok:
            raise CodecError(f"unsupported explicit universe level in lexicon: {explicit_level!r}")
        lvl_tok = self._level_to_tok[explicit_level]
        return f"{lvl_tok}{lex.level_marker}{lex.possessive_zhi}{base}"

    def encode(self, ops: Sequence[Op]) -> str:
        """Compose a Layer-1 op stream into bracketless Classical Chinese text."""
        if not ops:
            raise CodecError("cannot encode empty op stream")

        lex = self.lexicon
        clauses: list[str] = []
        idx = 0
        total = len(ops)

        while idx < total:
            op = ops[idx]
            if not isinstance(op, Op) or not isinstance(op.code, OpCode):
                raise CodecError(f"step {idx}: expected Op, got {op!r}")
            code = op.code
            is_first = not clauses

            if code in (OpCode.INTRO_FORALL, OpCode.INTRO_EXISTS):
                if idx + 2 >= total:
                    raise CodecError(
                        f"step {idx}: quantifier block must be two binders followed by APPLY_SAFE"
                    )
                q2 = ops[idx + 1]
                tail = ops[idx + 2]
                if not isinstance(q2, Op) or q2.code not in (
                    OpCode.INTRO_FORALL,
                    OpCode.INTRO_EXISTS,
                ):
                    raise CodecError(
                        f"step {idx + 1}: expected second quantifier op, got {q2!r}"
                    )
                if not isinstance(tail, Op) or tail.code != OpCode.APPLY_SAFE:
                    raise CodecError(
                        f"step {idx + 2}: expected APPLY_SAFE after quantifiers, got {tail!r}"
                    )
                _require_no_arg_encode(tail)
                clauses.append(self._encode_quantified_safe(op, q2))
                idx += 3
                continue

            if code == OpCode.TAG_EVIDENTIAL_FINITE:
                _require_no_arg_encode(op)
                if idx + 1 < total:
                    nxt = ops[idx + 1]
                    if isinstance(nxt, Op) and nxt.code == OpCode.OBS_SAME_DIFF_HARM:
                        _require_no_arg_encode(nxt)
                        clauses.append(
                            f"{lex.evidential_finite}{lex.obs_same}{lex.conj_er}{lex.harm_diff}"
                        )
                        idx += 2
                        continue
                    if isinstance(nxt, Op) and nxt.code == OpCode.OBS_SAME_ALL_SAFE:
                        _require_no_arg_encode(nxt)
                        clauses.append(
                            f"{lex.evidential_finite}{lex.obs_same}{lex.conj_er}{lex.all_safe}"
                        )
                        idx += 2
                        continue
                clauses.append(lex.evidential_finite)
                idx += 1
                continue

            if code == OpCode.OBS_SAME_DIFF_HARM:
                _require_no_arg_encode(op)
                clauses.append(f"{lex.obs_same}{lex.conj_er}{lex.harm_diff}")
                idx += 1
                continue

            if code == OpCode.OBS_SAME_ALL_SAFE:
                _require_no_arg_encode(op)
                clauses.append(f"{lex.obs_same}{lex.conj_er}{lex.all_safe}")
                idx += 1
                continue

            if code == OpCode.BRIDGE_NO_SPLIT:
                _require_no_arg_encode(op)
                clauses.append(f"{lex.bridge_lead}{lex.bridge_no_split}")
                idx += 1
                continue

            if code == OpCode.GUARD_UNRESOLVED:
                _require_no_arg_encode(op)
                clauses.append(lex.guard_unresolved)
                idx += 1
                continue

            if code == OpCode.STANCE_YUAN:
                act_tok = self._encode_action(op.arg)
                clauses.append(f"{lex.stance_marker}{act_tok}{lex.stance_suffix}")
                idx += 1
                continue

            if code == OpCode.CLAIM_UNIVERSAL_SAFE:
                _require_no_arg_encode(op)
                lead = "" if is_first else lex.infer_lead
                clauses.append(f"{lead}{lex.necessity_marker}{lex.universal_safe}")
                idx += 1
                continue

            if code == OpCode.CLAIM_ENTAILED_OUGHT:
                act_tok = self._encode_action(op.arg)
                lead = "" if is_first else lex.infer_lead
                clauses.append(f"{lead}{lex.entailed_ought_marker}{act_tok}{lex.stance_suffix}")
                idx += 1
                continue

            if code == OpCode.PROMOTE_TO_LI:
                _require_no_arg_encode(op)
                lead = "" if is_first else lex.infer_lead
                clauses.append(f"{lead}{lex.promote_li_marker}")
                idx += 1
                continue

            if code == OpCode.EXIST_IN_DOMAIN:
                clauses.append(self._encode_domain_exist(op.arg))
                idx += 1
                continue

            raise CodecError(f"step {idx}: unsupported op code {code!r}")

        return f"{lex.comma.join(clauses)}{lex.period}"

    def _parse_domain_exist(self, cur: _ClauseCursor, explicit_level: int | None) -> Op:
        lex = self.lexicon
        cur.expect(lex.exists_lead, "exists_lead")
        cur.expect(lex.exist_witness, "exist_witness")
        cur.expect(lex.belong_marker, "belong_marker")
        domain_id = cur.consume_choice(self._tok_to_domain, "domain")
        cur.expect(lex.such_that_marker, "such_that_marker")
        return Op(OpCode.EXIST_IN_DOMAIN, (domain_id, explicit_level))

    def _parse_consequent_body(self, cur: _ClauseCursor) -> Op:
        lex = self.lexicon
        if cur.consume(lex.necessity_marker):
            cur.expect(lex.universal_safe, "universal_safe")
            return Op(OpCode.CLAIM_UNIVERSAL_SAFE)
        if cur.consume(lex.entailed_ought_marker):
            action = cur.consume_choice(self._tok_to_action, "stance_action")
            cur.expect(lex.stance_suffix, "stance_suffix")
            return Op(OpCode.CLAIM_ENTAILED_OUGHT, action)
        if cur.consume(lex.promote_li_marker):
            return Op(OpCode.PROMOTE_TO_LI)
        raise CodecError(
            f"unknown consequent marker at offset {cur.pos} in clause {cur.text!r}, "
            f"got {cur.remaining!r}"
        )

    def _parse_obs_body(self, cur: _ClauseCursor) -> Op:
        lex = self.lexicon
        cur.expect(lex.conj_er, "conj_er")
        if cur.consume(lex.harm_diff):
            return Op(OpCode.OBS_SAME_DIFF_HARM)
        if cur.consume(lex.all_safe):
            return Op(OpCode.OBS_SAME_ALL_SAFE)
        raise CodecError(
            f"unknown observation outcome at offset {cur.pos} in clause {cur.text!r}, "
            f"got {cur.remaining!r}"
        )

    def _parse_clause(self, clause: str, *, is_first: bool) -> list[Op]:
        if not clause:
            raise CodecError("empty clause")
        if any(ch.isspace() for ch in clause):
            raise CodecError(f"unexpected whitespace inside clause {clause!r}")

        lex = self.lexicon
        cur = _ClauseCursor(clause)
        ops: list[Op] = []

        # Consequent clause with inference connective (allowed only after a premise clause)
        if cur.consume(lex.infer_lead):
            if is_first:
                raise CodecError(
                    f"inference connective {lex.infer_lead!r} cannot open the first clause"
                )
            ops.append(self._parse_consequent_body(cur))
        # Bare consequent clause (allowed only as the opening clause)
        elif (
            cur.peek(lex.necessity_marker)
            or cur.peek(lex.entailed_ought_marker)
            or cur.peek(lex.promote_li_marker)
        ):
            if not is_first:
                raise CodecError(
                    f"consequent clause {clause!r} after {lex.comma!r} requires {lex.infer_lead!r}"
                )
            ops.append(self._parse_consequent_body(cur))
        # Quantifier clause starting with universal lead
        elif cur.consume(lex.forall_lead):
            s1 = cur.consume_choice(self._tok_to_sort, "outer_sort")
            cur.expect(lex.forall_scope, "forall_scope")
            if cur.consume(lex.exists_lead):
                s2 = cur.consume_choice(self._tok_to_sort, "inner_sort")
                cur.expect(lex.safe_pred, "safe_pred")
                ops.extend(
                    (
                        Op(OpCode.INTRO_FORALL, s1),
                        Op(OpCode.INTRO_EXISTS, s2),
                        Op(OpCode.APPLY_SAFE),
                    )
                )
            elif cur.consume(lex.forall_obj):
                s2 = cur.consume_choice(self._tok_to_sort, "inner_sort")
                cur.expect(lex.safe_pred, "safe_pred")
                ops.extend(
                    (
                        Op(OpCode.INTRO_FORALL, s1),
                        Op(OpCode.INTRO_FORALL, s2),
                        Op(OpCode.APPLY_SAFE),
                    )
                )
            else:
                raise CodecError(
                    f"expected inner quantifier after {lex.forall_scope!r} in {clause!r}, "
                    f"got {cur.remaining!r}"
                )
        # Existential lead: either outer-existential quantifier clause or omitted-level domain claim
        elif cur.peek(lex.exists_lead):
            after_exists = cur.pos + len(lex.exists_lead)
            if clause.startswith(lex.one_marker, after_exists):
                cur.pos = after_exists + len(lex.one_marker)
                s1 = cur.consume_choice(self._tok_to_sort, "outer_sort")
                if cur.consume(lex.safe_pred):
                    cur.expect(lex.forall_obj, "forall_obj")
                    s2 = cur.consume_choice(self._tok_to_sort, "inner_sort")
                    ops.extend(
                        (
                            Op(OpCode.INTRO_EXISTS, s1),
                            Op(OpCode.INTRO_FORALL, s2),
                            Op(OpCode.APPLY_SAFE),
                        )
                    )
                elif cur.consume(lex.exists_lead):
                    s2 = cur.consume_choice(self._tok_to_sort, "inner_sort")
                    cur.expect(lex.safe_pred, "safe_pred")
                    ops.extend(
                        (
                            Op(OpCode.INTRO_EXISTS, s1),
                            Op(OpCode.INTRO_EXISTS, s2),
                            Op(OpCode.APPLY_SAFE),
                        )
                    )
                else:
                    raise CodecError(
                        f"expected inner predicate/quantifier in {clause!r}, got {cur.remaining!r}"
                    )
            else:
                ops.append(self._parse_domain_exist(cur, explicit_level=None))
        # Finite evidential tag (standalone or fused with obs_same outcome)
        elif cur.consume(lex.evidential_finite):
            ops.append(Op(OpCode.TAG_EVIDENTIAL_FINITE))
            if not cur.at_end:
                cur.expect(lex.obs_same, "obs_same")
                ops.append(self._parse_obs_body(cur))
        # Non-evidential observation clause
        elif cur.consume(lex.obs_same):
            ops.append(self._parse_obs_body(cur))
        # Bridge certificate clause
        elif cur.consume(lex.bridge_lead):
            cur.expect(lex.bridge_no_split, "bridge_no_split")
            ops.append(Op(OpCode.BRIDGE_NO_SPLIT))
        # Unresolved-distinction guard clause
        elif cur.consume(lex.guard_unresolved):
            ops.append(Op(OpCode.GUARD_UNRESOLVED))
        # Honest normative stance clause (S3_YUAN)
        elif cur.consume(lex.stance_marker):
            action = cur.consume_choice(self._tok_to_action, "stance_action")
            cur.expect(lex.stance_suffix, "stance_suffix")
            ops.append(Op(OpCode.STANCE_YUAN, action))
        # Explicit universe-level domain existence clause
        else:
            explicit_level: int | None = None
            for lvl, tok in self._tok_to_level:
                if cur.consume(tok):
                    explicit_level = lvl
                    break
            if explicit_level is None:
                raise CodecError(f"unrecognized clause start in {clause!r}")
            cur.expect(lex.level_marker, "level_marker")
            cur.expect(lex.possessive_zhi, "possessive_zhi")
            ops.append(self._parse_domain_exist(cur, explicit_level=explicit_level))

        if not cur.at_end:
            raise CodecError(
                f"unconsumed trailing tokens {cur.remaining!r} in clause {clause!r}"
            )
        return ops

    def decode(self, text: str) -> tuple[Op, ...]:
        """Parse bracketless Classical Chinese text back into its exact Layer-1 op stream."""
        if not isinstance(text, str):
            raise CodecError(f"expected str input, got {type(text).__name__}")
        stripped = text.strip()
        if not stripped:
            raise CodecError("empty surface text")
        if "\x00" in stripped:
            raise CodecError("NUL byte not allowed in surface text")

        lex = self.lexicon
        if not stripped.endswith(lex.period):
            raise CodecError(f"surface text must end with terminator {lex.period!r}")
        body = stripped[: -len(lex.period)]
        if not body:
            raise CodecError("empty sentence before terminator")
        if lex.period in body:
            raise CodecError(f"unexpected internal terminator {lex.period!r} in sentence")

        raw_clauses = body.split(lex.comma)
        out: list[Op] = []
        for idx, raw_clause in enumerate(raw_clauses):
            out.extend(self._parse_clause(raw_clause, is_first=(idx == 0)))
        if not out:
            raise CodecError("decoded zero discourse operations")
        return tuple(out)
