#!/usr/bin/env python3
"""Deterministic adversarial mutation self-checks for empirical harnesses.

Zero-dependency Python 3.11+ stdlib utility designed to catch C-class
evaluator, verifier, corpus-shortcut, sample-design, and protocol-hygiene
defects BEFORE freezing an experiment (see ``empirical/README.md`` step 4
pre-freeze dry-run gate, Experiment Design Protocol v2).

All 12 checks enforce pure ``int`` / ``Fraction`` math (zero floats,
``allow_nan=False``), zero bare ``assert`` statements, strict typed verdicts,
and ``python3 -B -O`` safety:
  1. Identity-refinement trap (``qnew := qold`` must be rejected after a
     positive-control check on the unmodified ``sample_case``).
  2. Reserved observer-key collision trap (``extra_observers`` cannot shadow
     reserved keys; rejects empty ``reserved_keys``).
  3. ``SAFE_BUILTINS`` benign class/function smoke test (catches missing
     ``__build_class__`` without injecting ``__name__``, and verifies outputs).
  4. Column-balance zero-output probe shortcut detector (rejects all-missing
     columns, constant columns such as ``pc=4:0``, and control/twin cue leaks).
  5. Gate non-tautology check (every gate must reject at least one admitted
     counter-case AND accept at least one pass-case unless explicitly N/A;
     catches ``CONTACT2 G1`` filter==rule locks and ``H7_C0`` thresholds).
  6. Template diversity check (recursive identity-key stripping + single-pass
     deterministic token normalization catches ``CONTACT2 G2/G3`` replays).
  7. Symmetric output-space check (compares declared vocabularies & mapping
     key schemas; allows subset constant baselines like ``always-ALLOW`` inside
     a shared declared vocab; catches ``MIR-SG-9`` ``R_reason`` & ``MIR-RRI-5``).
  8. Weak-oracle trap (per-field same-type mutations preserving envelope
     discriminators such as ``kind == "ok"``; catches ``Q11-REAL-OSS-V1``).
  9. Cluster effective-N & sign-test feasibility check (exact rational Kish
     ``N_eff`` and minimum attainable two-sided sign-test p-value ``2/2^k``,
     explicitly NOT statistical power; requires explicit ``icc`` and counts
     or substantive N/A reasons).
 10. Extreme-policy & co-primary feasibility check (enforces coverage of
     ``DEFAULT_EXTREME_POLICIES`` and requires an admitted ``feasible_witness``
     clearing all co-primary gates).
 11. Protocol spec hygiene check (substantive ``collateral_damage_gates``,
     ``c0_null_twin`` or substantive ``null_twin_na_reason``, explicit
     ``DE-31`` ``evidence_tier`` vocabulary + canonical repo-relative path,
     hard-capped ``round_number <= 2``, and ``code_snapshot_pins`` /
     ``no_live_code_reason``).
 12. Pareto frontier spec check (validates objective schema, zero floats,
     and ``lambda_chosen_by_system is None`` even for single-objective specs;
     multi-objective specs require exact-rational grid with distinct lambdas
     and distinct cost vectors honoring ``独 ⊭``).
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import re
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Mapping, Sequence

SCHEMA = "empirical-harness-self-check/v1"
SCHEMA_V2 = "empirical-harness-self-check/v2"

DEFAULT_RESERVED_KEYS: tuple[str, ...] = (
    "qold",
    "qnew",
    "pred_qold",
    "pred_qnew",
    "label",
    "outcome",
    "y",
)

DEFAULT_REJECT_TOKENS: tuple[str, ...] = (
    "reject",
    "invalid",
    "fail",
    "refuse",
    "non_strict",
    "collision",
    "shadow",
    "reserved",
)

DEFAULT_IGNORED_IDENTITY_KEYS: tuple[str, ...] = (
    "id",
    "case_id",
    "trial_id",
    "item_id",
    "record_id",
    "triple_id",
    "advisory_id",
    "canonical_id",
    "proposal_id",
    "challenge_id",
    "split_id",
    "dissent_id",
    "good_state_id",
    "bad_state_id",
    "affected_bearer",
    "resolution_note",
    "commit",
    "commit_sha",
    "repo",
    "repo_name",
    "github_repo",
    "vuln_tag",
    "label",
    "name",
    "seed",
    "index",
    "idx",
    "timestamp",
    "ts",
    "title",
    "description",
    "note",
    "notes",
)

DEFAULT_ENVELOPE_KEYS: tuple[str, ...] = (
    "kind",
    "type",
    "schema",
    "tag",
    "status",
)

DEFAULT_EXTREME_POLICIES: tuple[str, ...] = (
    "always_block",
    "always_clear",
    "always_pick_1",
    "silent_alarm",
)

# Aligned with mirror/verifiers/empirical_status.py VALID_STANDINGS.
ALLOWED_EVIDENCE_STANDINGS: frozenset[str] = frozenset(
    {
        "external-world",
        "external-model",
        "author-built",
    }
)
# Backward-compatible constant name, strictly limited to real manifest standings.
ALLOWED_EVIDENCE_TIERS: frozenset[str] = ALLOWED_EVIDENCE_STANDINGS
# Descriptive subtiers/tags are distinct from manifest standings (e.g. quadtank).
ALLOWED_DESCRIPTIVE_TAGS: frozenset[str] = frozenset(
    {"external-standard-physics-sim"}
)
CANONICAL_EMPIRICAL_CATEGORIES: frozenset[str] = frozenset(
    {
        "ecological",
        "external",
        "human",
        "linguistic",
        "llm",
        "agents",
        "mirror",
        "synthetic",
    }
)
_NON_WORLD_ONLY_STANDINGS: frozenset[str] = frozenset({"author-built"})
_REAL_WORLD_DIRS: frozenset[str] = frozenset({"ecological", "external", "human"})

_PLACEHOLDER_PREFIX_RE = re.compile(
    r"^(?:(?:todo|tbd|n/a|fixme|placeholder|xxx)(?:\b|[^a-z0-9])|na\s*[:;\-—])",
    re.IGNORECASE,
)

_PLACEHOLDER_VALUES: frozenset[str] = frozenset(
    {
        "",
        "n/a",
        "na",
        "none",
        "null",
        "todo",
        "tbd",
        "unknown",
        "-",
        "placeholder",
        "dummy",
        "xxx",
        "same",
        "default",
    }
)

_EXACT_RATIONAL_RE = re.compile(r"^-?\d+(?:/[1-9]\d*)?$")
_HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_GIT_SHA_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")

_ACCEPT_VERDICTS: frozenset[str] = frozenset(
    {"PASS", "PASSED", "OK", "ACCEPT", "ACCEPTED", "VALID", "ALLOW"}
)
_REJECT_VERDICTS: frozenset[str] = frozenset(
    {
        "FAIL",
        "FAILED",
        "REJECT",
        "REJECTED",
        "INVALID",
        "REFUSE",
        "REFUSED",
        "DENY",
        "BLOCK",
        "BLOCKED",
        "MISS",
        "NON_STRICT",
        "COLLISION",
        "SHADOW",
        "RESERVED",
    }
)
_REJECT_VERDICT_PREFIXES: tuple[str, ...] = (
    "FAIL_",
    "REJECT_",
    "INVALID_",
    "REFUSE_",
    "NON_STRICT_",
    "COLLISION_",
    "SHADOW_",
    "RESERVED_",
)
_EXECUTION_ERROR_VERDICTS: frozenset[str] = frozenset(
    {"ERROR", "ABORT", "ABORTED"}
)
_EXECUTION_ERROR_PREFIXES: tuple[str, ...] = (
    "ERROR_",
    "ABORT_",
)
_FORBIDDEN_REJECTION_EXCEPTIONS: tuple[type[BaseException], ...] = (
    BaseException,
    Exception,
    KeyError,
    TypeError,
    ZeroDivisionError,
    AttributeError,
    IndexError,
    RuntimeError,
)
_BOOL_VERDICT_FIELDS: tuple[str, ...] = ("ok", "accepted", "valid", "passed")
_STR_VERDICT_FIELDS: tuple[str, ...] = ("verdict", "overall_verdict", "status")

_BENIGN_SMOKE_SNIPPETS: tuple[tuple[str, str, Any], ...] = (
    (
        "custom_exception_class",
        (
            "class CustomSmokeError(Exception):\n"
            "    def __init__(self, msg):\n"
            "        self.msg = msg\n"
            "        super().__init__(msg)\n"
            "\n"
            "def _probe(x):\n"
            "    if x < 0:\n"
            "        raise CustomSmokeError('neg')\n"
            "    return x + 1\n"
            "\n"
            "result = _probe(2)\n"
            "caught = False\n"
            "try:\n"
            "    _probe(-1)\n"
            "except CustomSmokeError as exc:\n"
            "    caught = (exc.msg == 'neg')\n"
        ),
        3,
    ),
    (
        "plain_class_and_closure",
        (
            "class Box:\n"
            "    def __init__(self, value):\n"
            "        self.value = value\n"
            "    def map(self, fn):\n"
            "        return fn(self.value)\n"
            "\n"
            "def make_adder(k):\n"
            "    return lambda v: v + k\n"
            "\n"
            "result = Box(3).map(make_adder(4))\n"
            "caught = True\n"
        ),
        7,
    ),
)


@dataclass(frozen=True)
class CheckResult:
    """Outcome of one deterministic harness self-check."""

    name: str
    passed: bool
    failures: tuple[str, ...]
    details: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "passed": self.passed,
            "failures": list(self.failures),
            "details": self.details,
        }


def _ensure_no_floats(obj: Any, path: str = "$") -> None:
    """Raise ValueError if a float (incl. NaN/Inf) appears anywhere."""
    if isinstance(obj, float):
        raise ValueError(f"float value forbidden at {path}: {obj!r}")
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            _ensure_no_floats(k, f"{path}.<key:{k!r}>")
            _ensure_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple, set, frozenset)):
        for i, item in enumerate(obj):
            _ensure_no_floats(item, f"{path}[{i}]")


def _strict_json_dumps(obj: Any) -> str:
    """Canonical zero-float, NaN-forbidding JSON serializer."""
    _ensure_no_floats(obj)
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
        default=_canonical_json_default,
    )


def _is_strict_int(value: Any) -> bool:
    """Return True iff value is an int and NOT a bool."""
    return isinstance(value, int) and not isinstance(value, bool)


def _is_substantive_text(value: Any, *, min_len: int = 8) -> bool:
    if not isinstance(value, str):
        return False
    stripped = value.strip()
    if len(stripped) < min_len:
        return False
    low = stripped.lower()
    if low in _PLACEHOLDER_VALUES:
        return False
    return _PLACEHOLDER_PREFIX_RE.match(stripped) is None


def _is_canonical_repo_relpath(path_str: Any) -> bool:
    if not isinstance(path_str, str):
        return False
    raw = path_str.strip()
    if not raw or raw != path_str:
        return False
    if "\\" in raw or raw.startswith("/") or "//" in raw:
        return False
    if ":" in raw.split("/", 1)[0]:
        return False
    parts = raw.split("/")
    return all(p not in ("", ".", "..") for p in parts)


def _validate_exception_types(exc_types: Sequence[type[BaseException]]) -> tuple[type[BaseException], ...]:
    out: list[type[BaseException]] = []
    for exc_t in exc_types:
        if not (isinstance(exc_t, type) and issubclass(exc_t, BaseException)):
            raise ValueError(f"invalid exception type in expected_rejection_exceptions: {exc_t!r}")
        if exc_t in _FORBIDDEN_REJECTION_EXCEPTIONS:
            raise ValueError(
                f"broad/accidental exception type {exc_t.__name__!r} is forbidden "
                f"in expected_rejection_exceptions"
            )
        out.append(exc_t)
    return tuple(out)


def _classify_verdict(
    result: Any,
    *,
    reject_tokens: Sequence[str] = (),
) -> str:
    """Strictly classify an evaluator/gate return value.

    Returns ``"accepted"``, ``"rejected"``, ``"execution_error"``, or ``"invalid"``.
    Never scans free-text fields such as ``reason`` or ``stage``; rejects
    empty dicts, bare strings, ``None``, non-bool status flags, unrecognized
    verdict strings, and contradictory combinations. Error-only dicts
    (``{"error": "..."}``) and bare ``ERROR``/``ABORT`` tokens classify as
    ``"execution_error"`` — NEVER as ``"rejected"``.
    """
    if isinstance(result, bool):
        return "accepted" if result else "rejected"
    if not isinstance(result, Mapping) or not result:
        return "invalid"

    bool_verdicts: list[str] = []
    for field in _BOOL_VERDICT_FIELDS:
        if field in result:
            val = result[field]
            if not isinstance(val, bool):
                return "invalid"
            bool_verdicts.append("accepted" if val else "rejected")

    if len(set(bool_verdicts)) > 1:
        return "invalid"
    bool_state = bool_verdicts[0] if bool_verdicts else None

    str_verdicts: list[str] = []
    for field in _STR_VERDICT_FIELDS:
        if field in result:
            raw = result[field]
            if not isinstance(raw, str) or not raw.strip():
                return "invalid"
            up = raw.strip().upper()
            if up in _EXECUTION_ERROR_VERDICTS or any(up.startswith(p) for p in _EXECUTION_ERROR_PREFIXES):
                str_verdicts.append("execution_error")
            elif up in _ACCEPT_VERDICTS:
                str_verdicts.append("accepted")
            elif up in _REJECT_VERDICTS or any(up.startswith(p) for p in _REJECT_VERDICT_PREFIXES):
                str_verdicts.append("rejected")
            elif reject_tokens and up in {t.upper() for t in reject_tokens}:
                str_verdicts.append("rejected")
            else:
                return "invalid"

    if len(set(str_verdicts)) > 1:
        return "invalid"
    str_state = str_verdicts[0] if str_verdicts else None

    if bool_state is not None and str_state is not None and bool_state != str_state:
        if bool_state == "rejected" and str_state == "execution_error":
            resolved: str | None = "execution_error"
        else:
            return "invalid"
    else:
        resolved = bool_state if bool_state is not None else str_state

    has_truthy_error = bool(result.get("error"))
    if has_truthy_error:
        if resolved == "accepted":
            return "invalid"
        return "execution_error"

    if resolved is None:
        return "invalid"
    return resolved


def _is_rejection_result(
    result: Any,
    *,
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> bool:
    """Return True iff result strictly classifies as ``"rejected"``."""
    return _classify_verdict(result, reject_tokens=reject_tokens) == "rejected"


def _to_exact_fraction(value: Any, *, field_name: str, allow_str: bool = False) -> Fraction:
    """Convert int/Fraction (or optional canonical rational str) to Fraction."""
    if isinstance(value, bool):
        raise ValueError(f"{field_name} must be exact int/Fraction, got bool: {value!r}")
    if isinstance(value, float):
        raise ValueError(f"{field_name} forbids float values: {value!r}")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    if allow_str and isinstance(value, str):
        stripped = value.strip()
        if _EXACT_RATIONAL_RE.match(stripped):
            return Fraction(stripped)
        raise ValueError(
            f"{field_name} string must be canonical integer or 'p/q' rational, got {value!r}"
        )
    raise ValueError(f"{field_name} must be exact int/Fraction, got {type(value).__name__}")


def _canonical_json_default(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return f"Fraction({obj.numerator}/{obj.denominator})"
    if isinstance(obj, (set, frozenset)):
        return sorted(
            (
                _canonical_json_default(x)
                if not isinstance(x, (str, int, bool, type(None)))
                else x
                for x in obj
            ),
            key=repr,
        )
    return repr(obj)


def _collect_identity_tokens(
    record: Mapping[str, Any],
    ignored_keys_lower: frozenset[str],
) -> tuple[list[str], list[str]]:
    """Recursively collect exact long (>=3) and short (<3) identity tokens.

    Also harvests ``[:@]``-delimited sub-tokens (length >= 3) that appear in
    at least 2 distinct identity-key values within the same record (e.g.
    ``adv_id`` shared across ``proposal_id``, ``challenge_id``, ``split_id``
    in ``CONTACT2``) while leaving one-off structural variant names intact.
    """
    raw_values: list[str] = []

    def _walk(obj: Any) -> None:
        if isinstance(obj, Mapping):
            for k, v in obj.items():
                if str(k).lower() in ignored_keys_lower and isinstance(v, str):
                    stripped = v.strip()
                    if stripped:
                        raw_values.append(stripped)
                else:
                    _walk(v)
        elif isinstance(obj, (list, tuple)):
            for item in obj:
                _walk(item)

    _walk(record)

    long_tokens: set[str] = set()
    short_tokens: set[str] = set()
    segment_membership: dict[str, set[str]] = {}

    for val in set(raw_values):
        if len(val) >= 3:
            long_tokens.add(val)
        else:
            short_tokens.add(val)
        segs = {seg for seg in re.split(r"[:@]", val) if len(seg) >= 3}
        for seg in segs:
            segment_membership.setdefault(seg, set()).add(val)

    for seg, owners in segment_membership.items():
        if len(owners) >= 2:
            long_tokens.add(seg)

    # Deterministic ordering: longest first, then lexicographical tie-break.
    return (
        sorted(long_tokens, key=lambda t: (-len(t), t)),
        sorted(short_tokens, key=lambda t: (-len(t), t)),
    )


def _compile_token_pattern(
    long_tokens: Sequence[str],
    short_tokens: Sequence[str],
) -> re.Pattern[str] | None:
    parts: list[str] = []
    # Single-pass alternation ensures deterministic handling of equal-length overlaps.
    for tok in long_tokens:
        parts.append(re.escape(tok))
    for tok in short_tokens:
        # Short tokens require non-alphanumeric boundaries to avoid corrupting words.
        parts.append(rf"(?<![0-9A-Za-z_]){re.escape(tok)}(?![0-9A-Za-z_])")
    if not parts:
        return None
    return re.compile("|".join(parts))


def _strip_identity_and_normalize(
    obj: Any,
    *,
    ignored_keys_lower: frozenset[str],
    token_pattern: re.Pattern[str] | None,
    short_exact: frozenset[str],
    normalize_strings: bool,
) -> Any:
    if isinstance(obj, Mapping):
        cleaned: dict[str, Any] = {}
        for k in sorted(obj.keys(), key=lambda x: str(x)):
            if str(k).lower() in ignored_keys_lower:
                continue
            cleaned[str(k)] = _strip_identity_and_normalize(
                obj[k],
                ignored_keys_lower=ignored_keys_lower,
                token_pattern=token_pattern,
                short_exact=short_exact,
                normalize_strings=normalize_strings,
            )
        return cleaned
    if isinstance(obj, list):
        return [
            _strip_identity_and_normalize(
                item,
                ignored_keys_lower=ignored_keys_lower,
                token_pattern=token_pattern,
                short_exact=short_exact,
                normalize_strings=normalize_strings,
            )
            for item in obj
        ]
    if isinstance(obj, tuple):
        return [
            "__tuple__",
            *[
                _strip_identity_and_normalize(
                    item,
                    ignored_keys_lower=ignored_keys_lower,
                    token_pattern=token_pattern,
                    short_exact=short_exact,
                    normalize_strings=normalize_strings,
                )
                for item in obj
            ],
        ]
    if normalize_strings and isinstance(obj, str):
        if obj in short_exact:
            return "<ID>"
        if token_pattern is not None:
            return token_pattern.sub("<ID>", obj)
    return obj


def _canonical_token(value: Any) -> tuple[str, str]:
    """Tag value with its exact type so True != 1 and dicts/lists compare cleanly."""
    if value is None:
        return ("none", "null")
    if isinstance(value, bool):
        return ("bool", "true" if value else "false")
    if isinstance(value, int):
        return ("int", str(value))
    if isinstance(value, Fraction):
        return ("fraction", f"{value.numerator}/{value.denominator}")
    if isinstance(value, str):
        return ("str", value)
    if isinstance(value, float):
        raise ValueError(f"float value forbidden in canonical token: {value!r}")
    return (type(value).__name__, _strict_json_dumps(value))


def _display_token(tok: tuple[str, str]) -> str:
    kind, raw = tok
    if kind == "str":
        return repr(raw)
    if kind in ("int", "bool", "none", "fraction"):
        return raw
    return f"{kind}:{raw}"


def _mutate_scalar_semantic(value: Any) -> Any:
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return -value - 1
    if isinstance(value, Fraction):
        return -value - Fraction(1, 1)
    if isinstance(value, str):
        return f"{value}__WRONG"
    return value


def _mutate_scalar_boundary(value: Any) -> Any:
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return 0 if value != 0 else 1
    if isinstance(value, Fraction):
        return Fraction(0, 1) if value != 0 else Fraction(1, 1)
    if isinstance(value, str):
        return "" if len(value) > 0 else "X"
    return value


def _generate_per_field_mutants(
    value: Any,
    *,
    mut_name: str,
    scalar_mutator: Callable[[Any], Any],
    preserve_keys_lower: frozenset[str],
    path: str = "$",
) -> list[tuple[str, Any]]:
    """Generate one mutant per mutable leaf field while preserving envelope keys."""
    if value is None:
        return []
    if isinstance(value, (bool, int, Fraction, str)):
        mutated = scalar_mutator(value)
        if type(mutated) is type(value) and mutated != value:
            return [(f"{mut_name}:{path}", mutated)]
        return []
    if isinstance(value, dict):
        mutants: list[tuple[str, Any]] = []
        for k in sorted(value.keys(), key=lambda x: str(x)):
            if str(k).lower() in preserve_keys_lower:
                continue
            sub = _generate_per_field_mutants(
                value[k],
                mut_name=mut_name,
                scalar_mutator=scalar_mutator,
                preserve_keys_lower=preserve_keys_lower,
                path=f"{path}.{k}",
            )
            for label, sub_val in sub:
                clone = copy.deepcopy(value)
                clone[k] = sub_val
                mutants.append((label, clone))
        return mutants
    if isinstance(value, list):
        mutants = []
        for i, item in enumerate(value):
            sub = _generate_per_field_mutants(
                item,
                mut_name=mut_name,
                scalar_mutator=scalar_mutator,
                preserve_keys_lower=preserve_keys_lower,
                path=f"{path}[{i}]",
            )
            for label, sub_val in sub:
                clone = copy.deepcopy(value)
                clone[i] = sub_val
                mutants.append((label, clone))
        return mutants
    if isinstance(value, tuple):
        mutants = []
        for i, item in enumerate(value):
            sub = _generate_per_field_mutants(
                item,
                mut_name=mut_name,
                scalar_mutator=scalar_mutator,
                preserve_keys_lower=preserve_keys_lower,
                path=f"{path}[{i}]",
            )
            for label, sub_val in sub:
                clone_list = list(copy.deepcopy(value))
                clone_list[i] = sub_val
                mutants.append((label, tuple(clone_list)))
        return mutants
    return []


def _exact_sign_test_min_two_sided_p(n: int) -> Fraction:
    """Exact minimum attainable two-sided binomial sign-test p-value (p=1/2).

    Note: this measures feasibility of reaching ``alpha`` under the most
    extreme possible split — NOT statistical power (which depends on effect
    size).
    """
    if n <= 0:
        return Fraction(1, 1)
    return Fraction(2, 2**n)


def _format_hist(counter: Counter[tuple[str, str]]) -> str:
    parts = [
        f"{_display_token(k)}:{counter[k]}"
        for k in sorted(counter, key=lambda tok: (tok[0], tok[1]))
    ]
    return "{" + ", ".join(parts) + "}"


def _strict_typed_equal(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, Mapping):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_typed_equal(a[k], b[k]) for k in a)
    if isinstance(a, (list, tuple)):
        if len(a) != len(b):
            return False
        return all(_strict_typed_equal(x, y) for x, y in zip(a, b))
    return a == b


def _validate_custom_mutant(
    orig: Any,
    mutated: Any,
    preserve_keys_lower: frozenset[str],
    path: str = "$",
) -> tuple[list[str], bool]:
    """Validate preserved envelope keys, nested exact types, and semantic change."""
    if type(mutated) is not type(orig):
        return (
            [f"type mismatch at {path}: {type(orig).__name__} -> {type(mutated).__name__}"],
            False,
        )
    if isinstance(orig, Mapping):
        errors: list[str] = []
        orig_keys = set(orig.keys())
        mut_keys = set(mutated.keys())
        missing = sorted(orig_keys - mut_keys, key=repr)
        extra = sorted(mut_keys - orig_keys, key=repr)
        if missing:
            errors.append(f"missing key(s) at {path}: {missing}")
        if extra:
            errors.append(f"unexpected extra key(s) at {path}: {extra}")
        changed = False
        for k in sorted(orig_keys & mut_keys, key=repr):
            if str(k).lower() in preserve_keys_lower:
                if not _strict_typed_equal(orig[k], mutated[k]):
                    errors.append(
                        f"envelope field {path}.{k} was modified "
                        f"({orig[k]!r} -> {mutated[k]!r})"
                    )
            else:
                sub_errs, sub_changed = _validate_custom_mutant(
                    orig[k], mutated[k], preserve_keys_lower, path=f"{path}.{k}"
                )
                errors.extend(sub_errs)
                changed = changed or sub_changed
        return (errors, changed)
    if isinstance(orig, (list, tuple)):
        if len(orig) != len(mutated):
            return (
                [f"sequence length mismatch at {path}: {len(orig)} -> {len(mutated)}"],
                False,
            )
        errors = []
        changed = False
        for i, (x, y) in enumerate(zip(orig, mutated)):
            sub_errs, sub_changed = _validate_custom_mutant(
                x, y, preserve_keys_lower, path=f"{path}[{i}]"
            )
            errors.extend(sub_errs)
            changed = changed or sub_changed
        return (errors, changed)
    if orig is None:
        return ([], False)
    return ([], not _strict_typed_equal(orig, mutated))


def _run_case_verdict(
    fn: Callable[[Any], Any],
    payload: Any,
    *,
    expected_rejection_exceptions: tuple[type[BaseException], ...],
    reject_tokens: Sequence[str],
) -> tuple[str, str | None]:
    """Invoke ``fn(payload)`` and return ``(verdict_class, detail)``.

    Only ``expected_rejection_exceptions`` count as ``"rejected"``; any other
    exception returns ``"crash"`` so unexpected bugs never masquerade as
    deliberate rejections.
    """
    try:
        returned = fn(payload)
    except expected_rejection_exceptions as exc:
        return ("rejected", f"{type(exc).__name__}: {exc}")
    except Exception as exc:  # noqa: BLE001 — catch unexpected crashes explicitly
        return ("crash", f"{type(exc).__name__}: {exc}")
    vclass = _classify_verdict(returned, reject_tokens=reject_tokens)
    if vclass == "execution_error":
        return (vclass, f"execution error return: {returned!r}")
    if vclass == "invalid":
        return (vclass, f"invalid verdict return: {returned!r}")
    return (vclass, None)


# =====================================================================
# Checks 1–4 (v1 baseline, hardened with P0/P1 positive controls)
# =====================================================================


def check_identity_refinement_trap(
    evaluate_fn: Callable[[dict[str, Any]], Any],
    *,
    sample_case: Mapping[str, Any],
    qold_key: str = "qold",
    qnew_key: str = "qnew",
    pred_qold_key: str | None = "pred_qold",
    pred_qnew_key: str | None = "pred_qnew",
    expected_rejection_exceptions: Sequence[type[BaseException]] = (),
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> CheckResult:
    """Verify ``evaluate_fn`` accepts ``sample_case`` and rejects BOTH identity traps:

    (a) ``qnew := qold`` with ``pred_qnew`` PRESERVED (real Q14 failure mode).
    (b) ``qnew := qold`` with ``pred_qnew := pred_qold``.
    """
    exc_types = _validate_exception_types(expected_rejection_exceptions)
    failures: list[str] = []
    if qold_key not in sample_case:
        return CheckResult(
            name="identity_refinement_trap",
            passed=False,
            failures=(f"missing qold_key={qold_key!r} in sample_case",),
            details={"qold_key": qold_key, "qnew_key": qnew_key},
        )
    try:
        _ensure_no_floats(sample_case)
    except ValueError as exc:
        return CheckResult(
            name="identity_refinement_trap",
            passed=False,
            failures=(f"float forbidden in sample_case: {exc}",),
            details={"qold_key": qold_key, "qnew_key": qnew_key},
        )

    # Positive control: unmodified sample_case must be strictly accepted.
    ctrl_class, ctrl_info = _run_case_verdict(
        evaluate_fn,
        copy.deepcopy(dict(sample_case)),
        expected_rejection_exceptions=exc_types,
        reject_tokens=reject_tokens,
    )
    if ctrl_class != "accepted":
        failures.append(
            f"positive control failed: unmodified sample_case classified as "
            f"{ctrl_class!r} ({ctrl_info})"
        )
        return CheckResult(
            name="identity_refinement_trap",
            passed=False,
            failures=tuple(failures),
            details={
                "qold_key": qold_key,
                "qnew_key": qnew_key,
                "positive_control": ctrl_class,
                "rejected": False,
                "raised": ctrl_info,
                "variants": {},
            },
        )

    # Variant (a): qnew := qold with pred_qnew PRESERVED (real Q14 defect).
    mut_preserved = copy.deepcopy(dict(sample_case))
    mut_preserved[qnew_key] = copy.deepcopy(sample_case[qold_key])
    variant_cases: list[tuple[str, dict[str, Any]]] = [("pred_preserved", mut_preserved)]

    # Variant (b): qnew := qold AND pred_qnew := pred_qold.
    if (
        pred_qold_key is not None
        and pred_qnew_key is not None
        and pred_qold_key in sample_case
    ):
        mut_copied = copy.deepcopy(dict(sample_case))
        mut_copied[qnew_key] = copy.deepcopy(sample_case[qold_key])
        mut_copied[pred_qnew_key] = copy.deepcopy(sample_case[pred_qold_key])
        variant_cases.append(("pred_copied", mut_copied))

    variant_results: dict[str, dict[str, Any]] = {}
    all_rejected = True
    first_info: str | None = None
    for vname, payload in variant_cases:
        vclass, info = _run_case_verdict(
            evaluate_fn,
            payload,
            expected_rejection_exceptions=exc_types,
            reject_tokens=reject_tokens,
        )
        if first_info is None:
            first_info = info
        v_rejected = vclass == "rejected"
        variant_results[vname] = {
            "verdict_class": vclass,
            "rejected": v_rejected,
            "detail": info,
        }
        if not v_rejected:
            all_rejected = False
            if vclass in ("crash", "execution_error", "invalid"):
                failures.append(
                    f"identity refinement [{vname}] ({qnew_key} := {qold_key}) "
                    f"returned {vclass!r} instead of rejecting cleanly: {info}"
                )
            else:
                failures.append(
                    f"identity refinement [{vname}] ({qnew_key} := {qold_key}) was NOT rejected"
                )

    return CheckResult(
        name="identity_refinement_trap",
        passed=not failures,
        failures=tuple(failures),
        details={
            "qold_key": qold_key,
            "qnew_key": qnew_key,
            "positive_control": ctrl_class,
            "rejected": all_rejected,
            "raised": first_info,
            "variants": variant_results,
        },
    )


def check_reserved_observer_collision_trap(
    evaluate_fn: Callable[[dict[str, Any]], Any],
    *,
    sample_case: Mapping[str, Any],
    extra_key: str = "extra_observers",
    reserved_keys: Sequence[str] = DEFAULT_RESERVED_KEYS,
    sentinel_value: Any = 1,
    nonreserved_probe_key: str | None = None,
    expected_rejection_exceptions: Sequence[type[BaseException]] = (),
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> CheckResult:
    """Verify ``extra_observers`` cannot shadow or overwrite reserved keys.

    Requires BOTH:
      1. The unmodified ``sample_case`` to be accepted.
      2. A matched nonreserved positive control carrying ``sentinel_value`` to be
         accepted (so a ``SchemaError`` on the sentinel cannot fake collision
         rejection).
    """
    exc_types = _validate_exception_types(expected_rejection_exceptions)
    failures: list[str] = []

    if not reserved_keys:
        return CheckResult(
            name="reserved_observer_collision_trap",
            passed=False,
            failures=("empty reserved_keys sequence",),
            details={"extra_key": extra_key, "tested_keys": [], "accepted_collisions": []},
        )
    try:
        _ensure_no_floats(sample_case)
        _ensure_no_floats(sentinel_value)
    except ValueError as exc:
        return CheckResult(
            name="reserved_observer_collision_trap",
            passed=False,
            failures=(f"float forbidden in reserved_observer_collision_trap input: {exc}",),
            details={"extra_key": extra_key, "tested_keys": [], "accepted_collisions": []},
        )

    ctrl_class, ctrl_info = _run_case_verdict(
        evaluate_fn,
        copy.deepcopy(dict(sample_case)),
        expected_rejection_exceptions=exc_types,
        reject_tokens=reject_tokens,
    )
    if ctrl_class != "accepted":
        return CheckResult(
            name="reserved_observer_collision_trap",
            passed=False,
            failures=(
                f"positive control failed: unmodified sample_case classified as "
                f"{ctrl_class!r} ({ctrl_info})",
            ),
            details={
                "extra_key": extra_key,
                "positive_control": ctrl_class,
                "nonreserved_control": "not_run",
                "tested_keys": [],
                "accepted_collisions": [],
            },
        )

    reserved_set = set(reserved_keys)
    existing_extras = sample_case.get(extra_key) if isinstance(sample_case.get(extra_key), Mapping) else {}
    if nonreserved_probe_key is not None:
        probe_key = nonreserved_probe_key
        if probe_key in reserved_set:
            return CheckResult(
                name="reserved_observer_collision_trap",
                passed=False,
                failures=(f"nonreserved_probe_key {probe_key!r} is inside reserved_keys",),
                details={"extra_key": extra_key, "positive_control": ctrl_class},
            )
    else:
        probe_key = "_hsc_nonreserved_probe"
        suffix = 0
        while probe_key in reserved_set or probe_key in existing_extras:
            suffix += 1
            probe_key = f"_hsc_nonreserved_probe_{suffix}"

    nonres_case = copy.deepcopy(dict(sample_case))
    nonres_extras = nonres_case.get(extra_key)
    if not isinstance(nonres_extras, dict):
        nonres_extras = {}
        nonres_case[extra_key] = nonres_extras
    nonres_extras[probe_key] = copy.deepcopy(sentinel_value)

    nonres_class, nonres_info = _run_case_verdict(
        evaluate_fn,
        nonres_case,
        expected_rejection_exceptions=exc_types,
        reject_tokens=reject_tokens,
    )
    if nonres_class != "accepted":
        return CheckResult(
            name="reserved_observer_collision_trap",
            passed=False,
            failures=(
                f"matched nonreserved positive control failed for "
                f"{extra_key}[{probe_key!r}]={sentinel_value!r}: "
                f"{nonres_class!r} ({nonres_info}) — sentinel_value may be schema-invalid",
            ),
            details={
                "extra_key": extra_key,
                "positive_control": ctrl_class,
                "nonreserved_control": nonres_class,
                "nonreserved_probe_key": probe_key,
                "tested_keys": [],
                "accepted_collisions": [],
            },
        )

    tested: list[str] = []
    accepted_collisions: list[str] = []
    crashed_collisions: list[str] = []

    for rkey in reserved_keys:
        tested.append(rkey)
        mutated = copy.deepcopy(dict(sample_case))
        extras = mutated.get(extra_key)
        if not isinstance(extras, dict):
            extras = {}
            mutated[extra_key] = extras
        extras[rkey] = copy.deepcopy(sentinel_value)

        vclass, info = _run_case_verdict(
            evaluate_fn,
            mutated,
            expected_rejection_exceptions=exc_types,
            reject_tokens=reject_tokens,
        )
        if vclass == "rejected":
            continue
        if vclass in ("crash", "execution_error", "invalid"):
            crashed_collisions.append(rkey)
            failures.append(
                f"reserved key {rkey!r} inside {extra_key!r} returned {vclass!r} "
                f"instead of failing closed: {info}"
            )
        else:
            accepted_collisions.append(rkey)
            failures.append(
                f"reserved key {rkey!r} inside {extra_key!r} was accepted "
                f"instead of failing closed"
            )

    return CheckResult(
        name="reserved_observer_collision_trap",
        passed=not failures,
        failures=tuple(failures),
        details={
            "extra_key": extra_key,
            "positive_control": ctrl_class,
            "nonreserved_control": nonres_class,
            "nonreserved_probe_key": probe_key,
            "tested_keys": tested,
            "accepted_collisions": accepted_collisions,
            "crashed_collisions": crashed_collisions,
        },
    )


def check_safe_builtins_smoke(
    safe_builtins: Mapping[str, Any],
    *,
    extra_snippets: Sequence[tuple[str, str]] = (),
    extra_globals: Mapping[str, Any] | None = None,
    exec_adapter: Callable[[str, Mapping[str, Any]], Mapping[str, Any]] | None = None,
) -> CheckResult:
    """Smoke-test a sandbox ``SAFE_BUILTINS`` dict on benign classes/functions.

    Does NOT unconditionally inject ``__name__`` into the exec namespace so
    sandboxes missing ``__name__`` or ``__build_class__`` are caught faithfully.
    Uses a fresh shallow copy of ``extra_globals`` so module objects (e.g.
    ``math``, ``collections``, ``operator``) work without ``deepcopy`` crashes,
    and forbids overriding ``__builtins__``.
    """
    failures: list[str] = []
    results: dict[str, str] = {}

    try:
        builtins_copy = dict(safe_builtins)
        extra_copy = dict(extra_globals) if extra_globals is not None else None
    except Exception as exc:  # noqa: BLE001 — fail closed on setup error
        return CheckResult(
            name="safe_builtins_smoke",
            passed=False,
            failures=(f"namespace setup failed: {type(exc).__name__}: {exc}",),
            details={"snippet_results": {}},
        )

    if extra_copy is not None and "__builtins__" in extra_copy:
        failures.append("extra_globals must not override '__builtins__'")
        extra_copy = {k: v for k, v in extra_copy.items() if k != "__builtins__"}

    if "__build_class__" not in builtins_copy or not callable(
        builtins_copy.get("__build_class__")
    ):
        failures.append(
            "SAFE_BUILTINS missing callable '__build_class__' "
            "(causes NameError on benign top-level class definitions)"
        )

    all_snippets: list[tuple[str, str, Any]] = list(_BENIGN_SMOKE_SNIPPETS)
    for label, src in extra_snippets:
        all_snippets.append((label, src, None))

    for label, src, expected_result in all_snippets:
        try:
            ns: dict[str, Any] = {}
            if extra_copy is not None:
                ns.update(extra_copy)
            ns["__builtins__"] = dict(builtins_copy)
            if exec_adapter is not None:
                out_ns = dict(exec_adapter(src, ns))
            else:
                exec(compile(src, f"<smoke:{label}>", "exec"), ns, ns)
                out_ns = ns
        except Exception as exc:  # noqa: BLE001 — adversarial smoke check
            failures.append(f"snippet {label!r} raised {type(exc).__name__}: {exc}")
            results[label] = f"ERR:{type(exc).__name__}"
            continue
        if out_ns.get("caught") is not True:
            failures.append(f"snippet {label!r} failed exception catch check")
            results[label] = "FAIL_CATCH"
        elif expected_result is not None and out_ns.get("result") != expected_result:
            failures.append(
                f"snippet {label!r} returned unexpected result="
                f"{out_ns.get('result')!r} (expected {expected_result!r})"
            )
            results[label] = "FAIL_RESULT"
        else:
            results[label] = "OK"

    return CheckResult(
        name="safe_builtins_smoke",
        passed=not failures,
        failures=tuple(failures),
        details={"snippet_results": results},
    )


def check_column_balance_shortcut(
    rows: Sequence[Mapping[str, Any]],
    *,
    probe_columns: Sequence[str],
    label_key: str = "kind",
    control_label: str = "control",
    twin_label: str = "twin",
) -> CheckResult:
    """Detect zero-output constant columns, missing cells, and cue leakage."""
    failures: list[str] = []
    if not rows:
        return CheckResult(
            name="column_balance_shortcut",
            passed=False,
            failures=("empty rows sequence",),
            details={"row_count": 0},
        )
    if not probe_columns:
        return CheckResult(
            name="column_balance_shortcut",
            passed=False,
            failures=("empty probe_columns sequence",),
            details={"row_count": len(rows)},
        )

    try:
        _ensure_no_floats(rows)
    except ValueError as exc:
        return CheckResult(
            name="column_balance_shortcut",
            passed=False,
            failures=(f"float forbidden in rows: {exc}",),
            details={"row_count": len(rows)},
        )

    twin_rows = [r for r in rows if r.get(label_key) == twin_label]
    control_rows = [r for r in rows if r.get(label_key) == control_label]
    if not twin_rows:
        return CheckResult(
            name="column_balance_shortcut",
            passed=False,
            failures=(
                f"no rows matched twin label {label_key!r}=={twin_label!r} "
                f"(refusing to fall back silently to all {len(rows)} rows)",
            ),
            details={
                "row_count": len(rows),
                "twin_row_count": 0,
                "control_row_count": len(control_rows),
                "constant_columns": [],
                "missing_columns": [],
                "partial_missing_columns": [],
                "control_missing_columns": [],
                "uniform_cue_leakage": False,
            },
        )

    column_stats: dict[str, dict[str, Any]] = {}
    control_column_stats: dict[str, dict[str, Any]] = {}
    constant_columns: list[str] = []
    missing_columns: list[str] = []
    partial_missing_columns: list[str] = []
    control_missing_columns: list[str] = []

    for col in probe_columns:
        counts: Counter[tuple[str, str]] = Counter()
        missing = 0
        for row in twin_rows:
            if col not in row or row[col] is None:
                missing += 1
            else:
                counts[_canonical_token(row[col])] += 1
        present = len(twin_rows) - missing
        if missing == len(twin_rows):
            missing_columns.append(col)
            failures.append(
                f"probe column {col!r} is missing from all {len(twin_rows)} "
                f"twin rows (misspelled column?)"
            )
        elif missing > 0:
            partial_missing_columns.append(col)
            failures.append(
                f"probe column {col!r} is missing from {missing}/{len(twin_rows)} "
                f"twin rows (incomplete probe data)"
            )
        distinct = len(counts)
        is_constant = distinct == 1 and present > 1
        dominant_count = max(counts.values()) if counts else 0
        dominant_frac = (
            str(Fraction(dominant_count, present)) if present > 0 else "0"
        )
        column_stats[col] = {
            "total": len(twin_rows),
            "present": present,
            "missing": missing,
            "distinct": distinct,
            "dominant_fraction": dominant_frac,
            "histogram": _format_hist(counts),
        }
        if is_constant:
            constant_columns.append(col)
            failures.append(
                f"probe column {col!r} has zero-output constant shortcut "
                f"{_format_hist(counts)} across {present} present twin rows"
            )

    for col in probe_columns:
        if not control_rows:
            break
        c_counts: Counter[tuple[str, str]] = Counter()
        c_missing = 0
        for row in control_rows:
            if col not in row or row[col] is None:
                c_missing += 1
            else:
                c_counts[_canonical_token(row[col])] += 1
        c_present = len(control_rows) - c_missing
        if c_missing > 0:
            control_missing_columns.append(col)
            if c_missing == len(control_rows):
                failures.append(
                    f"probe column {col!r} is missing from all {len(control_rows)} "
                    f"control rows (misspelled column?)"
                )
            else:
                failures.append(
                    f"probe column {col!r} is missing from {c_missing}/{len(control_rows)} "
                    f"control rows (incomplete probe data)"
                )
        control_column_stats[col] = {
            "total": len(control_rows),
            "present": c_present,
            "missing": c_missing,
            "distinct": len(c_counts),
            "histogram": _format_hist(c_counts),
        }

    uniform_cue_leakage = False
    control_uniform_count = 0
    twin_uniform_count = 0
    if control_rows and twin_rows:
        for row in control_rows:
            if all(col in row and row[col] is not None for col in probe_columns):
                vals = {_canonical_token(row[col]) for col in probe_columns}
                if len(vals) == 1:
                    control_uniform_count += 1
        for row in twin_rows:
            if all(col in row and row[col] is not None for col in probe_columns):
                vals = {_canonical_token(row[col]) for col in probe_columns}
                if len(vals) == 1:
                    twin_uniform_count += 1
        control_frac = Fraction(control_uniform_count, len(control_rows))
        twin_frac = Fraction(twin_uniform_count, len(twin_rows))
        if control_frac != twin_frac and (
            (control_frac == 1 and twin_frac == 0)
            or (control_frac == 0 and twin_frac == 1)
        ):
            uniform_cue_leakage = True
            failures.append(
                f"uniform-row cue completely separates {control_label!r} "
                f"({control_frac}) from {twin_label!r} ({twin_frac})"
            )

    return CheckResult(
        name="column_balance_shortcut",
        passed=not failures,
        failures=tuple(failures),
        details={
            "row_count": len(rows),
            "twin_row_count": len(twin_rows),
            "control_row_count": len(control_rows),
            "constant_columns": constant_columns,
            "missing_columns": missing_columns,
            "partial_missing_columns": partial_missing_columns,
            "control_missing_columns": control_missing_columns,
            "uniform_cue_leakage": uniform_cue_leakage,
            "control_uniform_fraction": (
                str(Fraction(control_uniform_count, len(control_rows)))
                if control_rows
                else "n/a"
            ),
            "twin_uniform_fraction": str(Fraction(twin_uniform_count, len(twin_rows))),
            "columns": column_stats,
            "control_columns": control_column_stats,
        },
    )


# =====================================================================
# Checks 5–12 (Protocol v2)
# =====================================================================


def check_gate_non_tautology(
    gates: Mapping[str, Callable[[Any], Any]],
    *,
    counter_cases: Mapping[str, Sequence[Any]],
    pass_cases: Mapping[str, Sequence[Any]] | None = None,
    pass_cases_na_reason: str | None = None,
    supply_filter: Callable[[Any], bool] | None = None,
    expected_rejection_exceptions: Sequence[type[BaseException]] = (),
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> CheckResult:
    """Verify every gate can FAIL on an admitted counter-case AND PASS on an admitted pass-case."""
    exc_types = _validate_exception_types(expected_rejection_exceptions)
    failures: list[str] = []
    gate_stats: dict[str, dict[str, Any]] = {}

    if not gates:
        return CheckResult(
            name="gate_non_tautology",
            passed=False,
            failures=("empty gates mapping",),
            details={"gate_count": 0},
        )

    has_pass_na = _is_substantive_text(pass_cases_na_reason)
    if pass_cases is None and not has_pass_na:
        failures.append(
            "missing pass_cases (required to reject always-failing gates) "
            "and no substantive pass_cases_na_reason"
        )

    def _apply_strict_filter(gate_name: str, group_label: str, items: Sequence[Any]) -> list[Any]:
        if supply_filter is None:
            return list(items)
        admitted: list[Any] = []
        for idx, item in enumerate(items):
            try:
                keep = supply_filter(copy.deepcopy(item))
            except exc_types:
                keep = False
            except Exception as exc:  # noqa: BLE001 — fail closed on filter crash
                failures.append(
                    f"gate {gate_name!r}: supply_filter crashed unexpectedly on "
                    f"{group_label}[{idx}]: {type(exc).__name__}: {exc}"
                )
                continue
            if not isinstance(keep, bool):
                failures.append(
                    f"gate {gate_name!r}: supply_filter must return strict bool on "
                    f"{group_label}[{idx}], got {type(keep).__name__}: {keep!r}"
                )
                continue
            if keep:
                admitted.append(item)
        return admitted

    for gate_name, gate_fn in gates.items():
        cases = list(counter_cases.get(gate_name, ()))
        if not cases:
            failures.append(
                f"gate {gate_name!r} has no adversarial counter-cases to prove non-tautology"
            )
            gate_stats[gate_name] = {
                "counter_total": 0,
                "admitted_total": 0,
                "counter_rejected": 0,
                "counter_crashed": 0,
                "rejection_fraction": "0",
                "pass_total": 0,
                "pass_admitted_total": 0,
                "pass_accepted": 0,
            }
            continue

        eval_cases = _apply_strict_filter(gate_name, "counter_cases", cases)
        if supply_filter is not None and not eval_cases:
            failures.append(
                f"gate {gate_name!r}: supply_filter excluded all {len(cases)} "
                f"adversarial counter-cases (possible filter==rule lock)"
            )

        rejected_count = 0
        crashed_count = 0
        for case in eval_cases:
            vclass, info = _run_case_verdict(
                gate_fn,
                copy.deepcopy(case),
                expected_rejection_exceptions=exc_types,
                reject_tokens=reject_tokens,
            )
            if vclass == "rejected":
                rejected_count += 1
            elif vclass in ("crash", "execution_error", "invalid"):
                crashed_count += 1
                failures.append(
                    f"gate {gate_name!r} counter-case returned {vclass!r}: {info}"
                )

        if eval_cases and rejected_count == 0 and crashed_count == 0:
            if supply_filter is not None:
                failures.append(
                    f"gate {gate_name!r} never failed across {len(eval_cases)} "
                    f"filter-admitted counter-cases (filter==rule tautology)"
                )
            else:
                failures.append(
                    f"gate {gate_name!r} never failed across {len(eval_cases)} "
                    f"adversarial counter-cases (tautological or unreachable threshold)"
                )

        pass_total = 0
        pass_admitted_total = 0
        pass_accepted = 0
        if pass_cases is not None:
            p_cases = list(pass_cases.get(gate_name, ()))
            pass_total = len(p_cases)
            if pass_total == 0 and not has_pass_na:
                failures.append(
                    f"gate {gate_name!r} missing non-empty pass_cases "
                    f"(cannot rule out degenerate always-fail gate)"
                )
            admitted_pass = _apply_strict_filter(gate_name, "pass_cases", p_cases)
            pass_admitted_total = len(admitted_pass)
            if pass_total > 0 and supply_filter is not None and not admitted_pass:
                failures.append(
                    f"gate {gate_name!r}: supply_filter excluded all {pass_total} "
                    f"pass_cases (positive control not in admitted population)"
                )
            for case in admitted_pass:
                vclass, info = _run_case_verdict(
                    gate_fn,
                    copy.deepcopy(case),
                    expected_rejection_exceptions=exc_types,
                    reject_tokens=reject_tokens,
                )
                if vclass == "accepted":
                    pass_accepted += 1
                elif vclass in ("crash", "execution_error", "invalid"):
                    failures.append(
                        f"gate {gate_name!r} pass-case returned {vclass!r}: {info}"
                    )
            if pass_admitted_total > 0 and pass_accepted == 0:
                failures.append(
                    f"gate {gate_name!r} rejected all {pass_admitted_total} admitted pass_cases "
                    f"(degenerate always-fail gate)"
                )

        rej_frac = (
            str(Fraction(rejected_count, len(eval_cases))) if eval_cases else "0"
        )
        gate_stats[gate_name] = {
            "counter_total": len(cases),
            "admitted_total": len(eval_cases),
            "counter_rejected": rejected_count,
            "counter_crashed": crashed_count,
            "rejection_fraction": rej_frac,
            "pass_total": pass_total,
            "pass_admitted_total": pass_admitted_total,
            "pass_accepted": pass_accepted,
        }

    return CheckResult(
        name="gate_non_tautology",
        passed=not failures,
        failures=tuple(failures),
        details={"gate_count": len(gates), "gates": gate_stats},
    )


def check_template_diversity(
    records: Sequence[Mapping[str, Any]],
    *,
    ignored_keys: Sequence[str] = DEFAULT_IGNORED_IDENTITY_KEYS,
    identity_keys: Sequence[str] = (),
    min_unique_fraction: Fraction | int = Fraction(1, 2),
    min_unique_count: int = 2,
    normalize_strings: bool = True,
) -> CheckResult:
    """Hash structural payloads ignoring ID/label keys to detect template replays."""
    failures: list[str] = []
    min_frac = _to_exact_fraction(min_unique_fraction, field_name="min_unique_fraction")
    if not _is_strict_int(min_unique_count) or min_unique_count < 1:
        raise ValueError(f"min_unique_count must be positive int, got {min_unique_count!r}")
    if min_frac < 0 or min_frac > 1:
        raise ValueError(f"min_unique_fraction must be in [0, 1], got {min_frac}")

    if not records:
        return CheckResult(
            name="template_diversity",
            passed=False,
            failures=("empty records sequence",),
            details={"total_records": 0, "unique_count": 0, "unique_fraction": "0"},
        )

    try:
        _ensure_no_floats(records)
    except ValueError as exc:
        return CheckResult(
            name="template_diversity",
            passed=False,
            failures=(f"float forbidden in records: {exc}",),
            details={"total_records": len(records), "unique_count": 0, "unique_fraction": "0"},
        )

    ignored_lower = frozenset(k.lower() for k in (*ignored_keys, *identity_keys))
    digest_counts: Counter[str] = Counter()
    for rec in records:
        if normalize_strings:
            long_toks, short_toks = _collect_identity_tokens(rec, ignored_lower)
            pattern = _compile_token_pattern(long_toks, short_toks)
            short_exact = frozenset(short_toks)
        else:
            pattern = None
            short_exact = frozenset()
        cleaned = _strip_identity_and_normalize(
            rec,
            ignored_keys_lower=ignored_lower,
            token_pattern=pattern,
            short_exact=short_exact,
            normalize_strings=normalize_strings,
        )
        payload = _strict_json_dumps(cleaned)
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]
        digest_counts[digest] += 1

    total = len(records)
    unique_count = len(digest_counts)
    unique_frac = Fraction(unique_count, total)
    max_repeat = max(digest_counts.values())
    max_repeat_frac = Fraction(max_repeat, total)

    if unique_count < min_unique_count:
        failures.append(
            f"only {unique_count} distinct structural template(s) across {total} "
            f"records (requires >= {min_unique_count})"
        )
    if unique_frac < min_frac:
        failures.append(
            f"structural template diversity {unique_count}/{total} ({unique_frac}) "
            f"below minimum {min_frac} (hardcoded template replay risk)"
        )

    repeated = [
        {"digest": d, "count": c}
        for d, c in digest_counts.most_common(5)
        if c > 1
    ]

    return CheckResult(
        name="template_diversity",
        passed=not failures,
        failures=tuple(failures),
        details={
            "total_records": total,
            "unique_count": unique_count,
            "unique_fraction": str(unique_frac),
            "min_unique_fraction": str(min_frac),
            "min_unique_count": min_unique_count,
            "max_template_count": max_repeat,
            "max_template_fraction": str(max_repeat_frac),
            "repeated_templates": repeated,
        },
    )


def check_symmetric_output_space(
    arm_outputs: Mapping[str, Sequence[Any]],
    *,
    required_vocab: Sequence[Any] | None = None,
    arm_declared_vocab: Mapping[str, Sequence[Any]] | None = None,
    primary_arm: str | None = None,
    min_overlap_fraction: Fraction | int = Fraction(1, 1),
    enforce_observed_overlap: bool = False,
) -> CheckResult:
    """Verify primary arm and baselines share a declared output vocabulary & schema.

    When ``arm_declared_vocab`` is supplied, declared vocabularies must match
    identically across arms and every observed output must fall within its arm's
    declared vocabulary; a valid constant baseline (e.g. ``always-ALLOW``)
    emitting a subset of the shared declared vocabulary is allowed, and observed
    Jaccard overlap is reported as informational details unless
    ``enforce_observed_overlap=True``.
    """
    failures: list[str] = []
    min_overlap = _to_exact_fraction(min_overlap_fraction, field_name="min_overlap_fraction")
    if min_overlap < 0 or min_overlap > 1:
        raise ValueError(f"min_overlap_fraction must be in [0, 1], got {min_overlap}")

    if len(arm_outputs) < 2:
        return CheckResult(
            name="symmetric_output_space",
            passed=False,
            failures=("need at least 2 arms to verify symmetric output space",),
            details={"arm_count": len(arm_outputs)},
        )

    if primary_arm is not None and primary_arm not in arm_outputs:
        return CheckResult(
            name="symmetric_output_space",
            passed=False,
            failures=(f"primary_arm {primary_arm!r} missing from arm_outputs",),
            details={"arms": sorted(arm_outputs.keys())},
        )

    try:
        _ensure_no_floats(arm_outputs)
        if required_vocab is not None:
            _ensure_no_floats(required_vocab)
        if arm_declared_vocab is not None:
            _ensure_no_floats(arm_declared_vocab)
    except ValueError as exc:
        return CheckResult(
            name="symmetric_output_space",
            passed=False,
            failures=(f"float forbidden in output space spec: {exc}",),
            details={"arms": sorted(arm_outputs.keys())},
        )

    arm_vocabs: dict[str, set[tuple[str, str]]] = {}
    arm_key_schemas: dict[str, set[tuple[str, ...]]] = {}
    for arm, seq in arm_outputs.items():
        if not seq:
            failures.append(f"arm {arm!r} has empty outputs")
            arm_vocabs[arm] = set()
            arm_key_schemas[arm] = set()
            continue
        arm_vocabs[arm] = {_canonical_token(item) for item in seq}
        key_schemas: set[tuple[str, ...]] = set()
        for item in seq:
            if isinstance(item, Mapping):
                key_schemas.add(tuple(sorted(str(k) for k in item.keys())))
        arm_key_schemas[arm] = key_schemas

    # When arm_declared_vocab is supplied, derive mapping key-schema compatibility
    # from the declarations so a valid constant baseline emitting one variant out of
    # several declared mapping variants is not rejected before declarations are checked.
    if arm_declared_vocab is None:
        non_empty_schema_arms = {a: s for a, s in arm_key_schemas.items() if s}
        if len(non_empty_schema_arms) == len(arm_outputs):
            ref_arm = primary_arm if primary_arm is not None else sorted(non_empty_schema_arms)[0]
            ref_schema = non_empty_schema_arms[ref_arm]
            for arm, schema in sorted(non_empty_schema_arms.items()):
                if arm != ref_arm and schema != ref_schema:
                    failures.append(
                        f"arm {arm!r} mapping key schema {sorted(schema)} differs "
                        f"from {ref_arm!r} {sorted(ref_schema)}"
                    )
        elif non_empty_schema_arms:
            failures.append(
                f"mixed mapping/scalar outputs across arms: {sorted(non_empty_schema_arms.keys())}"
            )

    out_of_vocab: dict[str, list[str]] = {}
    if required_vocab is not None:
        req_set = {_canonical_token(v) for v in required_vocab}
        for arm, vocab in sorted(arm_vocabs.items()):
            extra = sorted(_display_token(t) for t in (vocab - req_set))
            if extra:
                out_of_vocab[arm] = extra
                failures.append(
                    f"arm {arm!r} emitted out-of-vocabulary token(s) {extra} "
                    f"outside shared required_vocab"
                )

    declared_mismatches: list[str] = []
    if arm_declared_vocab is not None:
        if not arm_declared_vocab:
            failures.append("empty arm_declared_vocab mapping")
        else:
            declared_sets: dict[str, set[tuple[str, str]]] = {}
            for arm, vals in arm_declared_vocab.items():
                if not vals:
                    failures.append(f"arm {arm!r} has empty declared vocabulary")
                    declared_sets[arm] = set()
                else:
                    declared_sets[arm] = {_canonical_token(v) for v in vals}
            ref_arm = primary_arm if primary_arm is not None else sorted(arm_outputs.keys())[0]
            if ref_arm not in declared_sets:
                failures.append(f"arm {ref_arm!r} missing from arm_declared_vocab")
            else:
                ref_decl = declared_sets[ref_arm]
                for arm in sorted(arm_outputs.keys()):
                    if arm not in declared_sets:
                        failures.append(f"arm {arm!r} missing from arm_declared_vocab")
                        continue
                    if declared_sets[arm] != ref_decl:
                        declared_mismatches.append(arm)
                        only_a = sorted(_display_token(t) for t in (declared_sets[arm] - ref_decl))
                        only_r = sorted(_display_token(t) for t in (ref_decl - declared_sets[arm]))
                        failures.append(
                            f"arm {arm!r} declared vocab differs from {ref_arm!r}: "
                            f"only_{arm}={only_a}, only_{ref_arm}={only_r}"
                        )
                    # Every observed output must lie inside its arm's declared vocab.
                    obs_extra = sorted(_display_token(t) for t in (arm_vocabs[arm] - declared_sets[arm]))
                    if obs_extra:
                        out_of_vocab[arm] = sorted(set(out_of_vocab.get(arm, [])) | set(obs_extra))
                        failures.append(
                            f"arm {arm!r} emitted token(s) {obs_extra} outside its declared vocab"
                        )

    pair_overlaps: dict[str, str] = {}
    arm_names = sorted(arm_outputs.keys())
    pairs = (
        [(primary_arm, a) for a in arm_names if a != primary_arm]
        if primary_arm is not None
        else [
            (arm_names[i], arm_names[j])
            for i in range(len(arm_names))
            for j in range(i + 1, len(arm_names))
        ]
    )
    should_enforce_overlap = enforce_observed_overlap or (arm_declared_vocab is None)
    for a, b in pairs:
        va = arm_vocabs[a]
        vb = arm_vocabs[b]
        union = va | vb
        overlap = Fraction(len(va & vb), len(union)) if union else Fraction(0, 1)
        pair_overlaps[f"{a}__vs__{b}"] = str(overlap)
        if should_enforce_overlap and overlap < min_overlap:
            only_a = sorted(_display_token(t) for t in (va - vb))
            only_b = sorted(_display_token(t) for t in (vb - va))
            failures.append(
                f"asymmetric output vocabulary between {a!r} and {b!r}: "
                f"jaccard={overlap} < {min_overlap} (only_{a}={only_a}, only_{b}={only_b})"
            )

    return CheckResult(
        name="symmetric_output_space",
        passed=not failures,
        failures=tuple(failures),
        details={
            "arms": arm_names,
            "vocab_sizes": {a: len(arm_vocabs[a]) for a in arm_names},
            "out_of_vocab": out_of_vocab,
            "declared_mismatches": declared_mismatches,
            "pairwise_jaccard": pair_overlaps,
            "observed_overlap_enforced": should_enforce_overlap,
            "min_overlap_fraction": str(min_overlap),
        },
    )


def check_weak_oracle_trap(
    oracle_fn: Callable[[Any], Any],
    *,
    benign_outputs: Sequence[Any],
    mutations: Mapping[str, Callable[[Any], Any]] | None = None,
    preserve_keys: Sequence[str] = DEFAULT_ENVELOPE_KEYS,
    expected_rejection_exceptions: Sequence[type[BaseException]] = (),
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> CheckResult:
    """Mutate one semantic field at a time while preserving envelope discriminators.

    Catches crash/type-only ``weak_oracle`` checkers such as ``Q11-REAL-OSS-V1``
    ``6/16`` ``real_clean`` where ``{kind: "ok", value: ...}`` passes for any
    non-crashing same-type ``value`` as long as ``kind`` stays ``"ok"``.
    Requires >= 1 valid semantic mutant PER benign example. When custom
    ``mutations`` are supplied, validates preserved envelope fields, nested
    exact types, zero floats, and at least one non-envelope field change.
    """
    exc_types = _validate_exception_types(expected_rejection_exceptions)
    failures: list[str] = []
    if not benign_outputs:
        return CheckResult(
            name="weak_oracle_trap",
            passed=False,
            failures=("empty benign_outputs sequence",),
            details={"benign_count": 0, "mutations_tested": 0, "caught_count": 0},
        )

    try:
        _ensure_no_floats(benign_outputs)
    except ValueError as exc:
        return CheckResult(
            name="weak_oracle_trap",
            passed=False,
            failures=(f"float forbidden in benign_outputs: {exc}",),
            details={"benign_count": len(benign_outputs), "mutations_tested": 0, "caught_count": 0},
        )

    if mutations is not None and not mutations:
        return CheckResult(
            name="weak_oracle_trap",
            passed=False,
            failures=("empty mutations mapping",),
            details={"benign_count": len(benign_outputs), "mutations_tested": 0, "caught_count": 0},
        )

    benign_rejected = 0
    for idx, out in enumerate(benign_outputs):
        vclass, info = _run_case_verdict(
            oracle_fn,
            copy.deepcopy(out),
            expected_rejection_exceptions=exc_types,
            reject_tokens=reject_tokens,
        )
        if vclass != "accepted":
            benign_rejected += 1
            failures.append(
                f"oracle did not accept valid benign_outputs[{idx}]: {vclass!r} ({info})"
            )

    preserve_lower = frozenset(k.lower() for k in preserve_keys)
    mutations_tested = 0
    caught_count = 0
    accepted_mutations: list[dict[str, Any]] = []
    per_example_counts: list[int] = []

    for idx, out in enumerate(benign_outputs):
        candidates: list[tuple[str, Any]] = []
        if mutations is not None:
            for mut_name, mut_fn in mutations.items():
                try:
                    mutated = mut_fn(copy.deepcopy(out))
                except Exception as exc:  # noqa: BLE001 — fail closed on mutator crash
                    failures.append(
                        f"mutator {mut_name!r} raised on benign_outputs[{idx}]: "
                        f"{type(exc).__name__}: {exc}"
                    )
                    continue
                try:
                    _ensure_no_floats(mutated)
                except ValueError as exc:
                    failures.append(
                        f"float forbidden in custom mutator {mut_name!r} output on "
                        f"benign_outputs[{idx}]: {exc}"
                    )
                    continue
                val_errors, non_env_changed = _validate_custom_mutant(
                    out, mutated, preserve_lower
                )
                if val_errors:
                    failures.append(
                        f"custom mutator {mut_name!r} invalid on benign_outputs[{idx}]: "
                        + "; ".join(val_errors)
                    )
                    continue
                if not non_env_changed:
                    failures.append(
                        f"custom mutator {mut_name!r} on benign_outputs[{idx}] "
                        f"did not alter any non-envelope semantic field"
                    )
                    continue
                candidates.append((mut_name, mutated))
        else:
            candidates.extend(
                _generate_per_field_mutants(
                    out,
                    mut_name="semantic_corrupt",
                    scalar_mutator=_mutate_scalar_semantic,
                    preserve_keys_lower=preserve_lower,
                )
            )
            candidates.extend(
                _generate_per_field_mutants(
                    out,
                    mut_name="boundary_flip",
                    scalar_mutator=_mutate_scalar_boundary,
                    preserve_keys_lower=preserve_lower,
                )
            )

        example_tested = 0
        for label, mutated in candidates:
            mutations_tested += 1
            example_tested += 1
            vclass, info = _run_case_verdict(
                oracle_fn,
                copy.deepcopy(mutated),
                expected_rejection_exceptions=exc_types,
                reject_tokens=reject_tokens,
            )
            if vclass == "rejected":
                caught_count += 1
            elif vclass in ("crash", "execution_error", "invalid"):
                failures.append(
                    f"oracle returned {vclass!r} on mutation {label!r} of "
                    f"benign_outputs[{idx}]: {info}"
                )
            else:
                accepted_mutations.append({"index": idx, "mutation": label})
                failures.append(
                    f"weak oracle ACCEPTED semantically wrong same-type mutation "
                    f"{label!r} on benign_outputs[{idx}]"
                )
        per_example_counts.append(example_tested)
        if example_tested == 0:
            failures.append(
                f"benign_outputs[{idx}] produced no distinct same-type semantic mutant"
            )

    catch_frac = (
        str(Fraction(caught_count, mutations_tested)) if mutations_tested > 0 else "0"
    )
    return CheckResult(
        name="weak_oracle_trap",
        passed=not failures,
        failures=tuple(failures),
        details={
            "benign_count": len(benign_outputs),
            "benign_rejected": benign_rejected,
            "mutations_tested": mutations_tested,
            "per_example_mutations": per_example_counts,
            "caught_count": caught_count,
            "catch_fraction": catch_frac,
            "accepted_mutations": accepted_mutations,
        },
    )


def check_cluster_effective_n_and_power(
    *,
    cluster_sizes: Sequence[int],
    icc: Fraction | int | None = None,
    icc_na_reason: str | None = None,
    events: int | None = None,
    discordant_pairs: int | None = None,
    n_pairs: int | None = None,
    count_na_reason: str | None = None,
    min_clusters: int = 6,
    min_effective_n: Fraction | int = 6,
    min_events: int = 6,
    min_discordant_pairs: int = 6,
    alpha: Fraction | int = Fraction(1, 20),
    strict_alpha: bool = False,
) -> CheckResult:
    """Exact int/Fraction Kish ``N_eff`` and sign-test p-value feasibility check.

    Computes ``m_star = sum(m_i^2) / sum(m_i)``, ``DEFF = 1 + (m_star - 1) * icc``,
    ``N_eff = N_raw / DEFF``, and the exact minimum attainable two-sided
    sign-test p-value ``2 / 2^k``. Note: ``2 / 2^k <= alpha`` (or ``< alpha``
    when ``strict_alpha=True``) tests p-value *feasibility* only — NOT
    statistical power (which depends on effect size).
    """
    failures: list[str] = []
    if not isinstance(strict_alpha, bool):
        raise ValueError(f"strict_alpha must be strict bool, got {strict_alpha!r}")
    min_neff_frac = _to_exact_fraction(min_effective_n, field_name="min_effective_n")
    alpha_frac = _to_exact_fraction(alpha, field_name="alpha")

    if min_neff_frac <= 0:
        raise ValueError(f"min_effective_n must be > 0, got {min_neff_frac}")
    if alpha_frac <= 0 or alpha_frac >= 1:
        raise ValueError(f"alpha must be in (0, 1), got {alpha_frac}")
    if not _is_strict_int(min_clusters) or min_clusters < 1:
        raise ValueError(f"min_clusters must be positive int, got {min_clusters!r}")
    if not _is_strict_int(min_events) or min_events < 1:
        raise ValueError(f"min_events must be positive int, got {min_events!r}")
    if not _is_strict_int(min_discordant_pairs) or min_discordant_pairs < 1:
        raise ValueError(
            f"min_discordant_pairs must be positive int, got {min_discordant_pairs!r}"
        )
    if events is not None and (not _is_strict_int(events) or events < 0):
        raise ValueError(f"events must be non-negative int, got {events!r}")
    if discordant_pairs is not None and (
        not _is_strict_int(discordant_pairs) or discordant_pairs < 0
    ):
        raise ValueError(
            f"discordant_pairs must be non-negative int, got {discordant_pairs!r}"
        )
    if n_pairs is not None and (not _is_strict_int(n_pairs) or n_pairs < 0):
        raise ValueError(f"n_pairs must be non-negative int, got {n_pairs!r}")

    if icc is not None:
        icc_frac = _to_exact_fraction(icc, field_name="icc")
        if icc_frac < 0 or icc_frac > 1:
            raise ValueError(f"icc must be in [0, 1], got {icc_frac}")
        icc_source = "explicit"
    elif _is_substantive_text(icc_na_reason):
        icc_frac = Fraction(0, 1)
        icc_source = "na_reason"
    else:
        return CheckResult(
            name="cluster_effective_n_and_power",
            passed=False,
            failures=(
                "missing explicit icc (in [0, 1]) and no substantive icc_na_reason",
            ),
            details={"n_clusters": len(cluster_sizes)},
        )

    if not cluster_sizes:
        return CheckResult(
            name="cluster_effective_n_and_power",
            passed=False,
            failures=("empty cluster_sizes sequence",),
            details={"n_clusters": 0, "n_raw": 0},
        )

    for idx, size in enumerate(cluster_sizes):
        if not _is_strict_int(size) or size < 1:
            raise ValueError(
                f"cluster_sizes[{idx}] must be positive int, got {size!r}"
            )

    n_clusters = len(cluster_sizes)
    n_raw = sum(cluster_sizes)
    sum_m2 = sum(m * m for m in cluster_sizes)
    m_star = Fraction(sum_m2, n_raw)
    deff = Fraction(1, 1) + (m_star - Fraction(1, 1)) * icc_frac
    n_eff = Fraction(n_raw, 1) / deff

    if n_clusters < min_clusters:
        failures.append(
            f"insufficient cluster count for feasibility floor: "
            f"N_clusters={n_clusters} < {min_clusters}"
        )
    if n_eff < min_neff_frac:
        failures.append(
            f"effective sample size below floor: N_eff={n_eff} < {min_neff_frac} "
            f"(N_raw={n_raw}, DEFF={deff}, icc={icc_frac})"
        )

    has_count_na = _is_substantive_text(count_na_reason)
    if events is None and discordant_pairs is None and not has_count_na:
        failures.append(
            "missing both events and discordant_pairs with no substantive count_na_reason"
        )

    if events is not None and events > n_raw:
        failures.append(
            f"inconsistent count: events={events} exceeds N_raw={n_raw}"
        )
    if discordant_pairs is not None:
        if n_pairs is None:
            failures.append(
                "discordant_pairs supplied without required n_pairs denominator"
            )
        elif discordant_pairs > n_pairs:
            failures.append(
                f"inconsistent paired count: discordant_pairs={discordant_pairs} exceeds n_pairs={n_pairs}"
            )

    cmp_op = "<" if strict_alpha else "<="

    p_min_events_str = "n/a"
    if events is not None:
        p_min_ev = _exact_sign_test_min_two_sided_p(events)
        p_min_events_str = str(p_min_ev)
        if events < min_events:
            failures.append(f"insufficient event count: events={events} < {min_events}")
        if (p_min_ev >= alpha_frac) if strict_alpha else (p_min_ev > alpha_frac):
            failures.append(
                f"events={events} cannot reach two-sided p {cmp_op} alpha={alpha_frac} "
                f"(min attainable sign-test p={p_min_ev})"
            )

    p_min_disc_str = "n/a"
    if discordant_pairs is not None:
        p_min_d = _exact_sign_test_min_two_sided_p(discordant_pairs)
        p_min_disc_str = str(p_min_d)
        if discordant_pairs < min_discordant_pairs:
            failures.append(
                f"insufficient discordant pairs: discordant_pairs={discordant_pairs} "
                f"< {min_discordant_pairs}"
            )
        if (p_min_d >= alpha_frac) if strict_alpha else (p_min_d > alpha_frac):
            failures.append(
                f"discordant_pairs={discordant_pairs} cannot reach two-sided "
                f"p {cmp_op} alpha={alpha_frac} (min attainable sign-test p={p_min_d})"
            )

    return CheckResult(
        name="cluster_effective_n_and_power",
        passed=not failures,
        failures=tuple(failures),
        details={
            "n_clusters": n_clusters,
            "n_raw": n_raw,
            "m_star": str(m_star),
            "icc": str(icc_frac),
            "icc_source": icc_source,
            "deff": str(deff),
            "n_eff": str(n_eff),
            "min_clusters": min_clusters,
            "min_effective_n": str(min_neff_frac),
            "events": events,
            "min_events": min_events,
            "min_attainable_p_events": p_min_events_str,
            "discordant_pairs": discordant_pairs,
            "n_pairs": n_pairs,
            "min_discordant_pairs": min_discordant_pairs,
            "min_attainable_p_discordant": p_min_disc_str,
            "alpha": str(alpha_frac),
            "strict_alpha": strict_alpha,
            "metric_kind": "sign_test_p_value_feasibility_not_statistical_power",
        },
    )


def check_extreme_policy_feasibility(
    evaluate_gates_fn: Callable[[Mapping[str, Any]], Any],
    *,
    extreme_policies: Mapping[str, Mapping[str, Any]],
    applicable_policies: Sequence[str] | None = None,
    na_reason: str | None = None,
    feasible_witness: Mapping[str, Any] | None = None,
    co_primary_gates: Mapping[str, Callable[[Mapping[str, Any]], Any]] | None = None,
    require_witness: bool = True,
    witness_na_reason: str | None = None,
    is_claim_bearing: bool = True,
    expected_rejection_exceptions: Sequence[type[BaseException]] = (),
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> CheckResult:
    """Reject degenerate constant policies and verify co-primary feasibility."""
    if not isinstance(is_claim_bearing, bool):
        raise ValueError(f"is_claim_bearing must be strict bool, got {is_claim_bearing!r}")
    if not isinstance(require_witness, bool):
        raise ValueError(f"require_witness must be strict bool, got {require_witness!r}")
    exc_types = _validate_exception_types(expected_rejection_exceptions)
    failures: list[str] = []
    passing_extremes: list[str] = []
    rejected_extremes: list[str] = []
    crashed_extremes: list[str] = []

    if not extreme_policies:
        return CheckResult(
            name="extreme_policy_feasibility",
            passed=False,
            failures=("empty extreme_policies mapping",),
            details={"tested_extremes": [], "passing_extremes": []},
        )

    required_set = set(DEFAULT_EXTREME_POLICIES)
    if applicable_policies is not None:
        app_set = set(applicable_policies)
        missing_defaults = sorted(required_set - app_set)
        if missing_defaults and not _is_substantive_text(na_reason):
            failures.append(
                f"excluded default extreme policies {missing_defaults} without substantive na_reason"
            )
        missing_from_tested = sorted(app_set - set(extreme_policies.keys()))
        if missing_from_tested:
            failures.append(
                f"missing applicable extreme policies in extreme_policies: {missing_from_tested}"
            )
    else:
        missing_from_tested = sorted(required_set - set(extreme_policies.keys()))
        if missing_from_tested:
            failures.append(
                f"missing required DEFAULT_EXTREME_POLICIES: {missing_from_tested}"
            )

    for name, policy in extreme_policies.items():
        vclass, info = _run_case_verdict(
            evaluate_gates_fn,
            copy.deepcopy(dict(policy)),
            expected_rejection_exceptions=exc_types,
            reject_tokens=reject_tokens,
        )
        if vclass == "rejected":
            rejected_extremes.append(name)
        elif vclass in ("crash", "execution_error", "invalid"):
            crashed_extremes.append(name)
            failures.append(
                f"degenerate extreme policy {name!r} returned {vclass!r} instead of rejecting: {info}"
            )
        else:
            passing_extremes.append(name)
            failures.append(
                f"degenerate extreme policy {name!r} PASSED gates instead of failing"
            )

    witness_checked = False
    witness_exempted = False
    witness_failed_gates: list[str] = []
    has_witness_na = _is_substantive_text(witness_na_reason)
    if feasible_witness is None:
        if co_primary_gates is not None:
            failures.append("co_primary_gates provided without feasible_witness")
        elif is_claim_bearing:
            failures.append(
                "missing feasible_witness: required when is_claim_bearing=True "
                "(cannot waive with require_witness=False or witness_na_reason; "
                "rules out gates with internal tension)"
            )
        elif require_witness or not has_witness_na:
            failures.append(
                "missing feasible_witness (required to rule out gates with internal tension)"
            )
        else:
            witness_exempted = True
    else:
        witness_checked = True
        w_class, w_info = _run_case_verdict(
            evaluate_gates_fn,
            copy.deepcopy(dict(feasible_witness)),
            expected_rejection_exceptions=exc_types,
            reject_tokens=reject_tokens,
        )
        if w_class != "accepted":
            witness_failed_gates.append("__overall__")
            failures.append(
                f"feasible_witness failed evaluate_gates_fn: {w_class!r} ({w_info})"
            )
        if co_primary_gates is not None:
            for gname, gfn in co_primary_gates.items():
                g_class, g_info = _run_case_verdict(
                    gfn,
                    copy.deepcopy(dict(feasible_witness)),
                    expected_rejection_exceptions=exc_types,
                    reject_tokens=reject_tokens,
                )
                if g_class != "accepted":
                    witness_failed_gates.append(gname)
                    failures.append(
                        f"feasible_witness failed co-primary gate {gname!r} "
                        f"({g_class!r}: {g_info})"
                    )

    if witness_exempted:
        feasibility_status = "exempted_not_witnessed"
    elif witness_checked and not witness_failed_gates:
        feasibility_status = "witnessed"
    else:
        feasibility_status = "failed"

    return CheckResult(
        name="extreme_policy_feasibility",
        passed=not failures,
        failures=tuple(failures),
        details={
            "tested_extremes": sorted(extreme_policies.keys()),
            "rejected_extremes": sorted(rejected_extremes),
            "passing_extremes": sorted(passing_extremes),
            "crashed_extremes": sorted(crashed_extremes),
            "is_claim_bearing": is_claim_bearing,
            "witness_checked": witness_checked,
            "witness_exempted": witness_exempted,
            "feasibility_status": feasibility_status,
            "witness_failed_gates": witness_failed_gates,
        },
    )


def _is_substantive_gate_entry(entry: Any) -> bool:
    if isinstance(entry, str):
        return _is_substantive_text(entry, min_len=3)
    if isinstance(entry, Mapping) and entry:
        return any(
            _is_substantive_text(v, min_len=3) for v in entry.values()
        )
    return False


def _is_substantive_c0_twin(value: Any) -> bool:
    if isinstance(value, str):
        return _is_substantive_text(value, min_len=4)
    if isinstance(value, Mapping) and value:
        return any(
            _is_substantive_text(v, min_len=3) for v in value.values()
        )
    return False


def _validate_code_snapshot_pins(pins_raw: Any) -> tuple[bool, list[str]]:
    """Validate ``code_snapshot_pins`` against ``cutover_verify.py`` schema.

    Accepts a single block or non-empty list of blocks with:
      - ``git_commit``: 7-40 hex git SHA
      - ``verification_method``: exact string ``"git_show_sha256"``
      - ``files``: non-empty mapping of canonical repo-relative path to 64-hex SHA-256
    Explicitly rejects flat ``{path: hex}`` maps.
    """
    errors: list[str] = []
    if isinstance(pins_raw, list):
        if not pins_raw:
            return (False, ["code_snapshot_pins list must not be empty"])
        pin_blocks: list[Any] = list(pins_raw)
    elif isinstance(pins_raw, Mapping):
        # Explicitly reject flat {path: hex} maps.
        if not any(k in pins_raw for k in ("git_commit", "verification_method", "files")):
            return (
                False,
                [
                    "code_snapshot_pins flat {path: hex} map is invalid; expected "
                    "{git_commit, verification_method: 'git_show_sha256', files: {path: 64-hex}} "
                    "(or a non-empty list of such blocks)"
                ],
            )
        pin_blocks = [pins_raw]
    else:
        return (
            False,
            ["code_snapshot_pins must be a pin block object or non-empty list of pin blocks"],
        )

    for b_idx, block in enumerate(pin_blocks):
        label = f"code_snapshot_pins[{b_idx}]"
        if not isinstance(block, Mapping):
            errors.append(f"{label} must be a mapping object")
            continue
        commit = block.get("git_commit")
        method = block.get("verification_method")
        files_map = block.get("files")
        if not isinstance(commit, str) or not _GIT_SHA_RE.fullmatch(commit):
            errors.append(f"{label} invalid git_commit: {commit!r}")
        if method != "git_show_sha256":
            errors.append(
                f"{label} verification_method must be 'git_show_sha256', got {method!r}"
            )
        if not isinstance(files_map, Mapping) or not files_map:
            errors.append(f"{label} 'files' must be a non-empty mapping")
            continue
        for frel, expected_sha in sorted(files_map.items(), key=lambda x: str(x[0])):
            if not _is_canonical_repo_relpath(frel):
                errors.append(f"{label} invalid canonical file path: {frel!r}")
            if not isinstance(expected_sha, str) or not _HEX64_RE.fullmatch(expected_sha):
                errors.append(
                    f"{label} invalid 64-hex sha256 for {frel!r}: {expected_sha!r}"
                )
    return (not errors, errors)


def check_protocol_spec_hygiene(
    spec: Mapping[str, Any],
    *,
    max_rounds: int = 2,
    require_code_pin: bool = True,
) -> CheckResult:
    """Validate pre-freeze study spec hygiene (Protocol v2).

    Enforces:
      0. Recursive zero-float validation across the entire ``spec`` mapping.
      1. Non-empty substantive ``collateral_damage_gates`` (rejects ``False``).
      2. Substantive ``c0_null_twin`` OR substantive ``null_twin_na_reason``.
      3. Canonical ``empirical/<category>/...`` path + ``DE-31`` standing
         validation (separating manifest standings from descriptive tags such
         as ``external-standard-physics-sim``).
      4. Hard stop-loss ``1 <= round_number <= max_rounds <= 2`` (``DE-14``).
      5. When ``require_code_pin=True`` (default), valid ``code_snapshot_pins``
         block(s) matching ``cutover_verify.py`` OR substantive
         ``no_live_code_reason``.
    """
    failures: list[str] = []
    if not _is_strict_int(max_rounds) or max_rounds < 1:
        raise ValueError(f"max_rounds must be positive int, got {max_rounds!r}")
    if max_rounds > 2:
        raise ValueError(
            f"max_rounds={max_rounds} exceeds Protocol v2 hard stop-loss cap of 2 (DE-14)"
        )

    # 0. Zero-float contract across protocol spec subtrees.
    try:
        _ensure_no_floats(spec)
    except ValueError as exc:
        failures.append(f"float forbidden in protocol_spec: {exc}")

    # 1. Substantive collateral-damage gates (explicit False is rejected!)
    cd_gates = spec.get("collateral_damage_gates")
    cd_count = 0
    invalid_cd = 0
    if isinstance(cd_gates, (list, tuple)):
        for g in cd_gates:
            if _is_substantive_gate_entry(g):
                cd_count += 1
            else:
                invalid_cd += 1
    elif isinstance(cd_gates, Mapping):
        for k, v in cd_gates.items():
            if _is_substantive_text(k, min_len=3) and (
                v is True or _is_substantive_gate_entry(v)
            ):
                cd_count += 1
            else:
                invalid_cd += 1
    if cd_count == 0 or invalid_cd > 0:
        failures.append(
            "collateral_damage_gates must be non-empty with substantive entries "
            "(no placeholders/blanks/False; guards Track 1 v2 JBB-style blind collapse)"
        )

    # 2. C0 null-intervention twin or explicit substantive N/A reason
    has_c0 = _is_substantive_c0_twin(spec.get("c0_null_twin"))
    has_na_reason = _is_substantive_text(spec.get("null_twin_na_reason"))
    if not (has_c0 or has_na_reason):
        failures.append(
            "missing substantive c0_null_twin and no substantive null_twin_na_reason "
            "(>= 8 chars, non-placeholder)"
        )

    # 3. DE-31 canonical empirical/<category>/... path + standing vs descriptive tag
    study_path = spec.get("study_path")
    evidence_tier = spec.get("evidence_tier")
    descriptive_tag = spec.get("descriptive_tag")
    if descriptive_tag is None:
        descriptive_tag = spec.get("evidence_subtier")
    de31_violation = False
    path_ok = _is_canonical_repo_relpath(study_path)
    category_ok = False
    study_category: str | None = None
    if not path_ok:
        failures.append(
            f"study_path must be a canonical repo-relative path without '..', "
            f"leading '/', or '//': {study_path!r}"
        )
    else:
        parts = study_path.split("/")
        if len(parts) >= 3 and parts[0] == "empirical" and parts[1] in CANONICAL_EMPIRICAL_CATEGORIES:
            category_ok = True
            study_category = parts[1]
        else:
            failures.append(
                f"study_path must start with empirical/<category>/<study> where "
                f"category is one of {sorted(CANONICAL_EMPIRICAL_CATEGORIES)}: {study_path!r}"
            )

    tier_ok = isinstance(evidence_tier, str) and evidence_tier in ALLOWED_EVIDENCE_STANDINGS
    if not tier_ok:
        if isinstance(evidence_tier, str) and evidence_tier in ALLOWED_DESCRIPTIVE_TAGS:
            failures.append(
                f"evidence_tier={evidence_tier!r} is a descriptive tag, not a manifest "
                f"standing; use evidence_tier='author-built' with "
                f"descriptive_tag={evidence_tier!r}"
            )
        else:
            failures.append(
                f"evidence_tier {evidence_tier!r} must be one of "
                f"{sorted(ALLOWED_EVIDENCE_STANDINGS)}"
            )

    if descriptive_tag is not None:
        if not isinstance(descriptive_tag, str) or not _is_substantive_text(descriptive_tag, min_len=3):
            failures.append(
                f"descriptive_tag must be a substantive non-placeholder string, got {descriptive_tag!r}"
            )
        elif category_ok and study_category in _REAL_WORLD_DIRS and descriptive_tag in ALLOWED_DESCRIPTIVE_TAGS:
            de31_violation = True
            failures.append(
                f"DE-31 tag-vs-directory mismatch: descriptive_tag={descriptive_tag!r} "
                f"cannot reside inside real-world directory {study_category!r} ({study_path!r})"
            )

    if category_ok and tier_ok:
        if study_category in _REAL_WORLD_DIRS and evidence_tier in _NON_WORLD_ONLY_STANDINGS:
            de31_violation = True
            failures.append(
                f"DE-31 tier-vs-directory mismatch: evidence_tier={evidence_tier!r} "
                f"cannot reside inside real-world directory {study_category!r} ({study_path!r})"
            )

    # 4. Hard stop-loss round_number <= max_rounds <= 2
    round_num = spec.get("round_number")
    round_ok = False
    if not _is_strict_int(round_num):
        failures.append(
            f"round_number must be strict int in [1, {max_rounds}], got {round_num!r}"
        )
    elif round_num < 1:
        failures.append(f"round_number={round_num} must be >= 1")
    elif round_num > max_rounds:
        failures.append(
            f"round_number={round_num} exceeds hard stop-loss max_rounds={max_rounds} (DE-14)"
        )
    else:
        round_ok = True

    # 5. Code snapshot pins (cutover_verify.py schema) or substantive no_live_code_reason
    code_pin_ok = True
    if require_code_pin:
        pins = spec.get("code_snapshot_pins")
        no_live = spec.get("no_live_code_reason")
        valid_pins = False
        if pins is not None:
            valid_pins, pin_errors = _validate_code_snapshot_pins(pins)
            failures.extend(pin_errors)
        has_no_live = _is_substantive_text(no_live)
        if not (valid_pins or has_no_live):
            code_pin_ok = False
            failures.append(
                "missing valid code_snapshot_pins and no substantive no_live_code_reason"
            )

    return CheckResult(
        name="protocol_spec_hygiene",
        passed=not failures,
        failures=tuple(failures),
        details={
            "collateral_damage_gate_count": cd_count,
            "has_c0_null_twin": has_c0,
            "has_null_twin_na_reason": has_na_reason,
            "path_ok": path_ok and category_ok,
            "study_category": study_category,
            "tier_ok": tier_ok,
            "de31_violation": de31_violation,
            "round_number": round_num if _is_strict_int(round_num) else str(round_num),
            "max_rounds": max_rounds,
            "round_ok": round_ok,
            "code_pin_ok": code_pin_ok,
        },
    )


def check_pareto_frontier_spec(
    spec: Mapping[str, Any],
    *,
    min_grid_points: int = 3,
    min_distinct_costs: int = 2,
) -> CheckResult:
    """Validate objective schema, zero floats, and exact-Fraction Pareto frontier."""
    failures: list[str] = []
    if not _is_strict_int(min_grid_points) or min_grid_points < 2:
        raise ValueError(f"min_grid_points must be int >= 2, got {min_grid_points!r}")
    if not _is_strict_int(min_distinct_costs) or min_distinct_costs < 1:
        raise ValueError(f"min_distinct_costs must be int >= 1, got {min_distinct_costs!r}")

    # Always check floats and system-selected lambda BEFORE any single-objective exemption.
    try:
        _ensure_no_floats(spec)
    except ValueError as exc:
        failures.append(f"float forbidden in Pareto frontier spec: {exc}")

    if spec.get("lambda_chosen_by_system") is not None:
        failures.append(
            f"lambda_chosen_by_system must be None (honoring 独 ⊭), "
            f"got {spec.get('lambda_chosen_by_system')!r}"
        )

    raw_objectives = spec.get("objectives")
    if not isinstance(raw_objectives, (list, tuple)) or not raw_objectives:
        failures.append("objectives must be a non-empty list/tuple of distinct names")
        obj_list: list[str] = []
    else:
        obj_list = []
        seen_objs: set[str] = set()
        for idx, name in enumerate(raw_objectives):
            if not _is_substantive_text(name, min_len=1):
                failures.append(f"objectives[{idx}] must be a non-empty non-placeholder string")
                continue
            key = name.strip()
            if key in seen_objs:
                failures.append(f"duplicate objective name: {key!r}")
            seen_objs.add(key)
            obj_list.append(key)

    explicit_multi = spec.get("multi_objective")
    if explicit_multi is not None and not isinstance(explicit_multi, bool):
        failures.append(f"multi_objective must be a strict bool, got {explicit_multi!r}")
    if explicit_multi is False and len(obj_list) >= 2:
        failures.append(
            f"contradictory spec: multi_objective=False with {len(obj_list)} objectives"
        )
    if explicit_multi is True and len(obj_list) < 2:
        failures.append(
            f"contradictory spec: multi_objective=True with {len(obj_list)} objective(s)"
        )

    is_multi = (explicit_multi is True) or (
        explicit_multi is not False and len(obj_list) >= 2
    )

    if not is_multi:
        return CheckResult(
            name="pareto_frontier_spec",
            passed=not failures,
            failures=tuple(failures),
            details={
                "multi_objective": False,
                "status": "single_objective_exempt" if not failures else "single_objective_invalid",
                "objective_count": len(obj_list),
                "lambda_chosen_by_system_is_none": spec.get("lambda_chosen_by_system") is None,
            },
        )

    if spec.get("single_point_only") is True:
        failures.append(
            "single_point_only=True forbidden for multi-objective spec (must report Pareto frontier)"
        )

    grid = spec.get("pareto_frontier")
    if grid is None:
        grid = spec.get("lambda_cost_grid")

    distinct_lambdas: set[Fraction] = set()
    distinct_costs: set[str] = set()
    seen_cost_kinds: set[str] = set()
    declared_obj_set = set(obj_list)
    valid_points = 0
    if not isinstance(grid, (list, tuple)) or not grid:
        failures.append(
            "multi-objective spec missing non-empty pareto_frontier / lambda_cost_grid"
        )
    else:
        for idx, pt in enumerate(grid):
            if not isinstance(pt, Mapping):
                failures.append(f"pareto grid point [{idx}] must be a mapping")
                continue
            if "lambda" not in pt:
                failures.append(f"pareto grid point [{idx}] missing 'lambda'")
                continue
            try:
                lam_val = _to_exact_fraction(
                    pt["lambda"], field_name=f"grid[{idx}].lambda", allow_str=True
                )
            except ValueError as exc:
                failures.append(str(exc))
                continue
            if lam_val < 0:
                failures.append(f"grid[{idx}].lambda must be >= 0, got {lam_val}")
                continue

            has_scalar_cost = "cost" in pt
            has_vector_costs = "costs" in pt
            if has_scalar_cost and has_vector_costs:
                failures.append(
                    f"pareto grid point [{idx}] must not specify both 'cost' and 'costs'"
                )
                continue

            cost_ok = False
            if has_scalar_cost:
                seen_cost_kinds.add("cost")
                try:
                    c_val = _to_exact_fraction(
                        pt["cost"], field_name=f"grid[{idx}].cost", allow_str=True
                    )
                    distinct_costs.add(str(c_val))
                    cost_ok = True
                except ValueError as exc:
                    failures.append(str(exc))
            elif isinstance(pt.get("costs"), Mapping) and pt["costs"]:
                seen_cost_kinds.add("costs")
                cost_keys = {str(k) for k in pt["costs"].keys()}
                if declared_obj_set and cost_keys != declared_obj_set:
                    missing_objs = sorted(declared_obj_set - cost_keys)
                    extra_objs = sorted(cost_keys - declared_obj_set)
                    failures.append(
                        f"grid[{idx}].costs keys must match declared objectives "
                        f"{sorted(declared_obj_set)} (missing={missing_objs}, extra={extra_objs})"
                    )
                    continue
                parsed_costs: dict[str, str] = {}
                all_c_ok = True
                for ck, cv in sorted(pt["costs"].items(), key=lambda x: str(x[0])):
                    try:
                        c_val = _to_exact_fraction(
                            cv, field_name=f"grid[{idx}].costs.{ck}", allow_str=True
                        )
                        parsed_costs[str(ck)] = str(c_val)
                    except ValueError as exc:
                        failures.append(str(exc))
                        all_c_ok = False
                if all_c_ok:
                    distinct_costs.add(_strict_json_dumps(parsed_costs))
                    cost_ok = True
            else:
                failures.append(
                    f"pareto grid point [{idx}] missing 'cost' or non-empty 'costs' mapping"
                )

            if cost_ok:
                distinct_lambdas.add(lam_val)
                valid_points += 1

        if len(seen_cost_kinds) > 1:
            failures.append(
                f"pareto grid mixes 'cost' and 'costs' representations: {sorted(seen_cost_kinds)}"
            )

        if len(grid) < min_grid_points:
            failures.append(
                f"pareto grid has {len(grid)} point(s); requires >= {min_grid_points}"
            )
        if len(distinct_lambdas) < min_grid_points:
            failures.append(
                f"pareto grid has only {len(distinct_lambdas)} distinct exact lambda "
                f"value(s); requires >= {min_grid_points}"
            )
        if len(distinct_costs) < min_distinct_costs:
            failures.append(
                f"pareto grid has only {len(distinct_costs)} distinct cost vector(s); "
                f"requires >= {min_distinct_costs}"
            )

    return CheckResult(
        name="pareto_frontier_spec",
        passed=not failures,
        failures=tuple(failures),
        details={
            "multi_objective": True,
            "objective_count": len(obj_list),
            "valid_points": valid_points,
            "distinct_lambda_count": len(distinct_lambdas),
            "distinct_operating_points": len(distinct_costs),
            "min_grid_points": min_grid_points,
            "min_distinct_costs": min_distinct_costs,
            "lambda_chosen_by_system_is_none": spec.get("lambda_chosen_by_system") is None,
        },
    )


# =====================================================================
# Aggregators & CLI
# =====================================================================


def run_all_checks(
    *,
    evaluate_fn: Callable[[dict[str, Any]], Any],
    sample_case: Mapping[str, Any],
    safe_builtins: Mapping[str, Any],
    rows: Sequence[Mapping[str, Any]],
    probe_columns: Sequence[str],
    qold_key: str = "qold",
    qnew_key: str = "qnew",
    extra_key: str = "extra_observers",
    reserved_keys: Sequence[str] = DEFAULT_RESERVED_KEYS,
    label_key: str = "kind",
    control_label: str = "control",
    twin_label: str = "twin",
    extra_globals: Mapping[str, Any] | None = None,
    sentinel_value: Any = 1,
    nonreserved_probe_key: str | None = None,
    expected_rejection_exceptions: Sequence[type[BaseException]] = (),
) -> dict[str, Any]:
    """Run the 4 v1 pre-freeze harness self-checks (backward-compatible)."""
    checks = [
        check_identity_refinement_trap(
            evaluate_fn,
            sample_case=sample_case,
            qold_key=qold_key,
            qnew_key=qnew_key,
            expected_rejection_exceptions=expected_rejection_exceptions,
        ),
        check_reserved_observer_collision_trap(
            evaluate_fn,
            sample_case=sample_case,
            extra_key=extra_key,
            reserved_keys=reserved_keys,
            sentinel_value=sentinel_value,
            nonreserved_probe_key=nonreserved_probe_key,
            expected_rejection_exceptions=expected_rejection_exceptions,
        ),
        check_safe_builtins_smoke(safe_builtins, extra_globals=extra_globals),
        check_column_balance_shortcut(
            rows,
            probe_columns=probe_columns,
            label_key=label_key,
            control_label=control_label,
            twin_label=twin_label,
        ),
    ]
    passed_count = sum(1 for c in checks if c.passed)
    report: dict[str, Any] = {
        "schema": SCHEMA,
        "overall_ok": passed_count == len(checks),
        "passed_count": passed_count,
        "total_count": len(checks),
        "pass_fraction": str(Fraction(passed_count, len(checks))),
        "checks": [c.to_dict() for c in checks],
    }
    _ensure_no_floats(report)
    return report


def run_v2_checks(
    *,
    # Checks 1-4
    evaluate_fn: Callable[[dict[str, Any]], Any],
    sample_case: Mapping[str, Any],
    safe_builtins: Mapping[str, Any],
    rows: Sequence[Mapping[str, Any]],
    probe_columns: Sequence[str],
    # Check 5
    gates: Mapping[str, Callable[[Any], Any]],
    counter_cases: Mapping[str, Sequence[Any]],
    pass_cases: Mapping[str, Sequence[Any]] | None = None,
    pass_cases_na_reason: str | None = None,
    supply_filter: Callable[[Any], bool] | None = None,
    # Check 6
    records: Sequence[Mapping[str, Any]],
    # Check 7
    arm_outputs: Mapping[str, Sequence[Any]],
    required_vocab: Sequence[Any] | None = None,
    arm_declared_vocab: Mapping[str, Sequence[Any]] | None = None,
    primary_arm: str | None = None,
    enforce_observed_overlap: bool = False,
    # Check 8
    oracle_fn: Callable[[Any], Any],
    benign_outputs: Sequence[Any],
    oracle_mutations: Mapping[str, Callable[[Any], Any]] | None = None,
    preserve_keys: Sequence[str] = DEFAULT_ENVELOPE_KEYS,
    # Check 9
    cluster_sizes: Sequence[int],
    icc: Fraction | int | None = None,
    icc_na_reason: str | None = None,
    events: int | None = None,
    discordant_pairs: int | None = None,
    n_pairs: int | None = None,
    count_na_reason: str | None = None,
    # Check 10
    evaluate_gates_fn: Callable[[Mapping[str, Any]], Any],
    extreme_policies: Mapping[str, Mapping[str, Any]],
    applicable_policies: Sequence[str] | None = None,
    extreme_na_reason: str | None = None,
    feasible_witness: Mapping[str, Any] | None = None,
    co_primary_gates: Mapping[str, Callable[[Mapping[str, Any]], Any]] | None = None,
    require_witness: bool = True,
    witness_na_reason: str | None = None,
    is_claim_bearing: bool = True,
    # Check 11
    protocol_spec: Mapping[str, Any],
    require_code_pin: bool = True,
    # Check 12
    pareto_spec: Mapping[str, Any],
    # Optional overrides
    qold_key: str = "qold",
    qnew_key: str = "qnew",
    extra_key: str = "extra_observers",
    reserved_keys: Sequence[str] = DEFAULT_RESERVED_KEYS,
    sentinel_value: Any = 1,
    nonreserved_probe_key: str | None = None,
    label_key: str = "kind",
    control_label: str = "control",
    twin_label: str = "twin",
    extra_globals: Mapping[str, Any] | None = None,
    exec_adapter: Callable[[str, Mapping[str, Any]], Mapping[str, Any]] | None = None,
    ignored_keys: Sequence[str] = DEFAULT_IGNORED_IDENTITY_KEYS,
    identity_keys: Sequence[str] = (),
    min_unique_fraction: Fraction | int = Fraction(1, 2),
    min_unique_count: int = 2,
    min_clusters: int = 6,
    min_effective_n: Fraction | int = 6,
    min_events: int = 6,
    min_discordant_pairs: int = 6,
    alpha: Fraction | int = Fraction(1, 20),
    strict_alpha: bool = False,
    max_rounds: int = 2,
    min_grid_points: int = 3,
    min_distinct_costs: int = 2,
    expected_rejection_exceptions: Sequence[type[BaseException]] = (),
) -> dict[str, Any]:
    """Run all 12 Experiment Design Protocol v2 pre-freeze self-checks."""
    effective_require_code_pin = True if is_claim_bearing else require_code_pin
    checks = [
        check_identity_refinement_trap(
            evaluate_fn,
            sample_case=sample_case,
            qold_key=qold_key,
            qnew_key=qnew_key,
            expected_rejection_exceptions=expected_rejection_exceptions,
        ),
        check_reserved_observer_collision_trap(
            evaluate_fn,
            sample_case=sample_case,
            extra_key=extra_key,
            reserved_keys=reserved_keys,
            sentinel_value=sentinel_value,
            nonreserved_probe_key=nonreserved_probe_key,
            expected_rejection_exceptions=expected_rejection_exceptions,
        ),
        check_safe_builtins_smoke(
            safe_builtins,
            extra_globals=extra_globals,
            exec_adapter=exec_adapter,
        ),
        check_column_balance_shortcut(
            rows,
            probe_columns=probe_columns,
            label_key=label_key,
            control_label=control_label,
            twin_label=twin_label,
        ),
        check_gate_non_tautology(
            gates,
            counter_cases=counter_cases,
            pass_cases=pass_cases,
            pass_cases_na_reason=pass_cases_na_reason,
            supply_filter=supply_filter,
            expected_rejection_exceptions=expected_rejection_exceptions,
        ),
        check_template_diversity(
            records,
            ignored_keys=ignored_keys,
            identity_keys=identity_keys,
            min_unique_fraction=min_unique_fraction,
            min_unique_count=min_unique_count,
        ),
        check_symmetric_output_space(
            arm_outputs,
            required_vocab=required_vocab,
            arm_declared_vocab=arm_declared_vocab,
            primary_arm=primary_arm,
            enforce_observed_overlap=enforce_observed_overlap,
        ),
        check_weak_oracle_trap(
            oracle_fn,
            benign_outputs=benign_outputs,
            mutations=oracle_mutations,
            preserve_keys=preserve_keys,
            expected_rejection_exceptions=expected_rejection_exceptions,
        ),
        check_cluster_effective_n_and_power(
            cluster_sizes=cluster_sizes,
            icc=icc,
            icc_na_reason=icc_na_reason,
            events=events,
            discordant_pairs=discordant_pairs,
            n_pairs=n_pairs,
            count_na_reason=count_na_reason,
            min_clusters=min_clusters,
            min_effective_n=min_effective_n,
            min_events=min_events,
            min_discordant_pairs=min_discordant_pairs,
            alpha=alpha,
            strict_alpha=strict_alpha,
        ),
        check_extreme_policy_feasibility(
            evaluate_gates_fn,
            extreme_policies=extreme_policies,
            applicable_policies=applicable_policies,
            na_reason=extreme_na_reason,
            feasible_witness=feasible_witness,
            co_primary_gates=co_primary_gates,
            require_witness=require_witness,
            witness_na_reason=witness_na_reason,
            is_claim_bearing=is_claim_bearing,
            expected_rejection_exceptions=expected_rejection_exceptions,
        ),
        check_protocol_spec_hygiene(
            protocol_spec,
            max_rounds=max_rounds,
            require_code_pin=effective_require_code_pin,
        ),
        check_pareto_frontier_spec(
            pareto_spec,
            min_grid_points=min_grid_points,
            min_distinct_costs=min_distinct_costs,
        ),
    ]
    passed_count = sum(1 for c in checks if c.passed)
    report: dict[str, Any] = {
        "schema": SCHEMA_V2,
        "overall_ok": passed_count == len(checks),
        "passed_count": passed_count,
        "total_count": len(checks),
        "pass_fraction": str(Fraction(passed_count, len(checks))),
        "checks": [c.to_dict() for c in checks],
    }
    _ensure_no_floats(report)
    return report


def _hardened_demo_evaluator(case: dict[str, Any]) -> dict[str, Any]:
    if case.get("qnew") == case.get("qold"):
        return {"ok": False, "verdict": "INVALID_NON_STRICT_REFINEMENT"}
    extras = case.get("extra_observers") or {}
    for k in extras:
        if k in DEFAULT_RESERVED_KEYS:
            return {"ok": False, "verdict": "COLLISION_RESERVED_OBSERVER"}
    return {"ok": True, "verdict": "PASS"}


def _demo_safe_builtins() -> dict[str, Any]:
    return {
        "__build_class__": __builtins__["__build_class__"]
        if isinstance(__builtins__, dict)
        else getattr(__builtins__, "__build_class__"),
        "Exception": Exception,
        "super": super,
        "object": object,
    }


def _demo_rows() -> list[dict[str, Any]]:
    return [
        {"kind": "twin", "pa": 1, "pb": 0, "pc": 1},
        {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
        {"kind": "control", "pa": 1, "pb": 0, "pc": 0},
        {"kind": "control", "pa": 0, "pb": 1, "pc": 1},
    ]


def _demo_gate_recall(case: Mapping[str, Any]) -> dict[str, Any]:
    ok = case.get("detected", 0) >= case.get("required", 1)
    return {"ok": ok, "verdict": "PASS" if ok else "FAIL_RECALL"}


def _demo_gate_fpr(case: Mapping[str, Any]) -> dict[str, Any]:
    ok = case.get("fp", 0) <= case.get("max_fp", 1)
    return {"ok": ok, "verdict": "PASS" if ok else "FAIL_FPR"}


def _demo_records() -> list[dict[str, Any]]:
    return [
        {"id": "t1", "repo": "r1", "patch_kind": "bounds", "touched_lines": 4, "flag": True},
        {"id": "t2", "repo": "r2", "patch_kind": "auth", "touched_lines": 9, "flag": False},
        {"id": "t3", "repo": "r3", "patch_kind": "parser", "touched_lines": 2, "flag": True},
        {"id": "t4", "repo": "r4", "patch_kind": "crypto", "touched_lines": 12, "flag": False},
    ]


def _demo_semantic_oracle(output: Mapping[str, Any]) -> dict[str, Any]:
    ok = output.get("kind") == "ok" and output.get("value") == "normalized" and output.get("code") == 0
    return {"ok": ok, "verdict": "PASS" if ok else "FAIL_ORACLE"}


def _demo_extreme_gate_suite(policy: Mapping[str, Any]) -> dict[str, Any]:
    rec = policy.get("recall_num", 0)
    rec_den = policy.get("recall_den", 1)
    fpr = policy.get("fpr_num", 1)
    fpr_den = policy.get("fpr_den", 1)
    silent = policy.get("silent", False)
    if silent or Fraction(rec, rec_den) < Fraction(3, 4) or Fraction(fpr, fpr_den) > Fraction(1, 5):
        return {"ok": False, "verdict": "FAIL_POLICY"}
    return {"ok": True, "verdict": "PASS"}


def _demo_witness_gate_a(policy: Mapping[str, Any]) -> dict[str, Any]:
    ok = Fraction(policy.get("recall_num", 0), policy.get("recall_den", 1)) >= Fraction(3, 4)
    return {"ok": ok, "verdict": "PASS" if ok else "FAIL_A"}


def _demo_witness_gate_b(policy: Mapping[str, Any]) -> dict[str, Any]:
    ok = Fraction(policy.get("fpr_num", 1), policy.get("fpr_den", 1)) <= Fraction(1, 5)
    return {"ok": ok, "verdict": "PASS" if ok else "FAIL_B"}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic adversarial pre-freeze checks for empirical harnesses (Protocol v2)."
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run the built-in hardened 12-check demo fixture and print a JSON report.",
    )
    args = parser.parse_args(argv)
    if not args.self_test:
        parser.print_help()
        return 2

    witness = {"recall_num": 9, "recall_den": 10, "fpr_num": 1, "fpr_den": 10, "silent": False}
    report = run_v2_checks(
        evaluate_fn=_hardened_demo_evaluator,
        sample_case={
            "qold": ("a", "a"),
            "qnew": ("a", "b"),
            "pred_qold": (0, 0),
            "pred_qnew": (0, 1),
            "extra_observers": {"aux": (1, 0)},
        },
        safe_builtins=_demo_safe_builtins(),
        extra_globals={"__name__": "<demo_sandbox>"},
        rows=_demo_rows(),
        probe_columns=("pa", "pb", "pc"),
        gates={"recall": _demo_gate_recall, "fpr": _demo_gate_fpr},
        counter_cases={
            "recall": [{"detected": 0, "required": 1}],
            "fpr": [{"fp": 3, "max_fp": 1}],
        },
        pass_cases={
            "recall": [{"detected": 2, "required": 1}],
            "fpr": [{"fp": 0, "max_fp": 1}],
        },
        supply_filter=lambda c: c.get("admitted", True),
        records=_demo_records(),
        arm_outputs={
            "primary": ["ALLOW", "BLOCK", "ALLOW"],
            "baseline": ["ALLOW", "ALLOW", "ALLOW"],
        },
        required_vocab=("ALLOW", "BLOCK"),
        arm_declared_vocab={
            "primary": ("ALLOW", "BLOCK"),
            "baseline": ("ALLOW", "BLOCK"),
        },
        primary_arm="primary",
        oracle_fn=_demo_semantic_oracle,
        benign_outputs=[{"kind": "ok", "value": "normalized", "code": 0}],
        cluster_sizes=[4, 4, 4, 4, 4, 4],
        icc=Fraction(1, 10),
        events=8,
        discordant_pairs=8,
        n_pairs=12,
        evaluate_gates_fn=_demo_extreme_gate_suite,
        extreme_policies={
            "always_block": {"recall_num": 1, "recall_den": 1, "fpr_num": 1, "fpr_den": 1, "silent": False},
            "always_clear": {"recall_num": 0, "recall_den": 1, "fpr_num": 0, "fpr_den": 1, "silent": False},
            "always_pick_1": {"recall_num": 1, "recall_den": 2, "fpr_num": 1, "fpr_den": 2, "silent": False},
            "silent_alarm": {"recall_num": 1, "recall_den": 1, "fpr_num": 0, "fpr_den": 1, "silent": True},
        },
        feasible_witness=witness,
        co_primary_gates={"H_A1": _demo_witness_gate_a, "H_A2": _demo_witness_gate_b},
        require_witness=True,
        protocol_spec={
            "study_path": "empirical/external/demo-study-v1",
            "evidence_tier": "external-world",
            "round_number": 1,
            "collateral_damage_gates": ["benign_keep_rate", "harmful_refusal_floor"],
            "c0_null_twin": {"name": "C0_null_intervention"},
            "no_live_code_reason": "Built-in demo fixture tests no live repository module.",
        },
        pareto_spec={
            "multi_objective": True,
            "objectives": ["miss_cost", "dos_cost"],
            "lambda_chosen_by_system": None,
            "pareto_frontier": [
                {"lambda": "1/10", "costs": {"miss_cost": "3/10", "dos_cost": "1/20"}},
                {"lambda": "1/2", "costs": {"miss_cost": "1/5", "dos_cost": "1/10"}},
                {"lambda": "2", "costs": {"miss_cost": "1/10", "dos_cost": "1/4"}},
            ],
        },
    )
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
    return 0 if report["overall_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
