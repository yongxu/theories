#!/usr/bin/env python3
"""Deterministic adversarial mutation self-checks for empirical harnesses.

Zero-dependency Python 3.11+ stdlib utility designed to catch C-class
evaluator, verifier, corpus-shortcut, power, and protocol-hygiene defects
BEFORE freezing an experiment (see ``empirical/README.md`` step 4 pre-freeze
dry-run gate, Experiment Design Protocol v2).

Checks included (all zero-float, exact ``int`` / ``Fraction``, ``python3 -B -O``
safe with explicit checks instead of bare ``assert``):
  1. Identity-refinement trap (``qnew := qold`` must be rejected).
  2. Reserved observer-key collision trap (``extra_observers`` cannot shadow
     reserved keys).
  3. ``SAFE_BUILTINS`` benign class/function smoke test (catches missing
     ``__build_class__`` as in ``Q11-REAL-OSS-V1`` ``RBV12``).
  4. Column-balance zero-output probe shortcut detector (catches unbalanced
     constant columns such as ``pc=4:0`` and control/twin cue leakage as in
     ``q14-genesis-v2`` ``track_b_open``).
  5. Gate non-tautology check (every gate can actually FAIL on at least one
     adversarial counter-case; catches ``CONTACT2 G1`` filter==rule locks and
     ``H7_C0`` unreachable thresholds).
  6. Template diversity check (hashes structural payloads ignoring ID/label
     keys to catch hardcoded template replays such as ``CONTACT2 G2/G3``).
  7. Symmetric output-space check (verifies primary arm and baselines share
     an output/verdict vocabulary and key schema; catches ``MIR-SG-9``
     ``R_reason`` and ``MIR-RRI-5`` asymmetric flagging).
  8. Weak-oracle trap (mutates benign outputs to semantically wrong same-type
     values to catch crash/type-only checkers such as ``Q11-REAL-OSS-V1``
     ``6/16`` ``real_clean``).
  9. Cluster effective-N and power check (exact ``int`` / ``Fraction`` Kish
     design-effect ``N_eff`` and minimum event/discordant-pair sign-test power;
     catches ``quadtank`` ``N_clusters=3`` and ``EBS Ph2`` ``2<6``).
 10. Extreme-policy and co-primary feasibility check (degenerate constant
     policies must fail gates; optional feasible witness must clear all
     co-primary gates simultaneously to catch ``reason-genesis`` ``H_A1`` vs
     ``H_A2`` mutual impossibility).
 11. Protocol spec hygiene check (non-empty ``collateral_damage_gates`` for
     ``Track 1 v2`` ``JBB`` protection, ``C0`` null-intervention twin or
     explicit ``null_twin_na_reason``, ``DE-31`` tier-vs-directory consistency,
     and ``round_number <= 2`` hard stop-loss).
 12. Pareto frontier spec check (multi-objective specs must declare exact-
     ``Fraction`` ``(lambda, cost)`` grid with ``lambda_chosen_by_system``
     unset, honoring ``独 ⊭``).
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
    "error",
    "refuse",
    "abort",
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
    "commit",
    "commit_sha",
    "repo",
    "repo_name",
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

DEFAULT_EXTREME_POLICIES: tuple[str, ...] = (
    "always_block",
    "always_clear",
    "always_pick_1",
    "silent_alarm",
)

_REAL_WORLD_DIRS: frozenset[str] = frozenset({"ecological", "external", "human"})
_AUTHOR_BUILT_TIERS: frozenset[str] = frozenset(
    {"author-built", "synthetic", "toy", "simulation", "cpu-toy"}
)
_PLACEHOLDER_REASONS: frozenset[str] = frozenset(
    {"", "n/a", "na", "none", "null", "todo", "tbd", "unknown", "-"}
)
_EXACT_RATIONAL_RE = re.compile(r"^-?\d+(?:/[1-9]\d*)?$")

_BENIGN_SMOKE_SNIPPETS: tuple[tuple[str, str], ...] = (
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


def _is_rejection_result(
    result: Any,
    *,
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> bool:
    """Return True iff an evaluator return value clearly indicates rejection."""
    if result is None:
        return True
    if isinstance(result, bool):
        return not result
    if isinstance(result, Mapping):
        if result.get("ok") is False or result.get("accepted") is False:
            return True
        if result.get("valid") is False or result.get("passed") is False:
            return True
        if result.get("error"):
            return True
        for field in ("status", "verdict", "overall_verdict", "stage", "reason"):
            raw = result.get(field)
            if isinstance(raw, str):
                low = raw.lower()
                if any(tok in low for tok in reject_tokens):
                    return True
    return False


def _ensure_no_floats(obj: Any, path: str = "$") -> None:
    """Raise ValueError if a float appears anywhere in a report structure."""
    if isinstance(obj, float):
        raise ValueError(f"float value forbidden at {path}: {obj!r}")
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            _ensure_no_floats(k, f"{path}.<key:{k!r}>")
            _ensure_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            _ensure_no_floats(item, f"{path}[{i}]")


def _is_strict_int(value: Any) -> bool:
    """Return True iff value is an int and NOT a bool."""
    return isinstance(value, int) and not isinstance(value, bool)


def _to_exact_fraction(value: Any, *, field_name: str, allow_str: bool = False) -> Fraction:
    """Convert int/Fraction (or optional canonical rational str) to Fraction.

    Explicitly rejects float and bool values to maintain zero-float exact math.
    """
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
        return sorted((_canonical_json_default(x) if not isinstance(x, (str, int, bool, type(None))) else x for x in obj), key=repr)
    return repr(obj)


def _strip_identity_and_normalize(
    obj: Any,
    *,
    ignored_keys_lower: frozenset[str],
    id_tokens: Sequence[str],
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
                id_tokens=id_tokens,
                normalize_strings=normalize_strings,
            )
        return cleaned
    if isinstance(obj, list):
        return [
            _strip_identity_and_normalize(
                item,
                ignored_keys_lower=ignored_keys_lower,
                id_tokens=id_tokens,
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
                    id_tokens=id_tokens,
                    normalize_strings=normalize_strings,
                )
                for item in obj
            ],
        ]
    if normalize_strings and isinstance(obj, str) and id_tokens:
        out = obj
        for tok in id_tokens:
            if tok in out:
                out = out.replace(tok, "<ID>")
        return out
    return obj


def _collect_id_tokens(record: Mapping[str, Any], ignored_keys_lower: frozenset[str]) -> list[str]:
    tokens: set[str] = set()
    for k, v in record.items():
        if str(k).lower() in ignored_keys_lower and isinstance(v, str):
            stripped = v.strip()
            if len(stripped) >= 3:
                tokens.add(stripped)
    # Replace longer tokens first so substrings do not leave fragments behind.
    return sorted(tokens, key=len, reverse=True)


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
    return (
        type(value).__name__,
        json.dumps(value, sort_keys=True, separators=(",", ":"), default=_canonical_json_default),
    )


def _display_token(tok: tuple[str, str]) -> str:
    kind, raw = tok
    if kind == "str":
        return repr(raw)
    if kind in ("int", "bool", "none", "fraction"):
        return raw
    return f"{kind}:{raw}"


def _mutate_semantic_corrupt(value: Any) -> Any:
    """Return a semantically wrong value preserving exact Python types."""
    if value is None:
        return None
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return -value - 1
    if isinstance(value, Fraction):
        return -value - Fraction(1, 1)
    if isinstance(value, str):
        return f"{value}__WRONG"
    if isinstance(value, list):
        if not value:
            return []
        mutated = [_mutate_semantic_corrupt(v) for v in value]
        if mutated == value and len(value) >= 2:
            mutated = list(reversed(value))
        return mutated
    if isinstance(value, tuple):
        if not value:
            return ()
        mutated_t = tuple(_mutate_semantic_corrupt(v) for v in value)
        if mutated_t == value and len(value) >= 2:
            mutated_t = tuple(reversed(value))
        return mutated_t
    if isinstance(value, dict):
        return {k: _mutate_semantic_corrupt(v) for k, v in value.items()}
    return value


def _mutate_boundary_flip(value: Any) -> Any:
    """Return a boundary-flipped same-type value (0<->1, empty<->non-empty)."""
    if value is None:
        return None
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return 0 if value != 0 else 1
    if isinstance(value, Fraction):
        return Fraction(0, 1) if value != 0 else Fraction(1, 1)
    if isinstance(value, str):
        return "" if len(value) > 0 else "X"
    if isinstance(value, list):
        return [_mutate_boundary_flip(v) for v in value]
    if isinstance(value, tuple):
        return tuple(_mutate_boundary_flip(v) for v in value)
    if isinstance(value, dict):
        return {k: _mutate_boundary_flip(v) for k, v in value.items()}
    return value


def _exact_sign_test_min_two_sided_p(n: int) -> Fraction:
    """Exact minimum attainable two-sided binomial sign-test p-value (p=1/2)."""
    if n <= 0:
        return Fraction(1, 1)
    return Fraction(2, 2**n)


def check_identity_refinement_trap(
    evaluate_fn: Callable[[dict[str, Any]], Any],
    *,
    sample_case: Mapping[str, Any],
    qold_key: str = "qold",
    qnew_key: str = "qnew",
    pred_qold_key: str | None = "pred_qold",
    pred_qnew_key: str | None = "pred_qnew",
) -> CheckResult:
    """Verify ``evaluate_fn`` rejects a degenerate ``qnew := qold`` case."""
    failures: list[str] = []
    if qold_key not in sample_case:
        return CheckResult(
            name="identity_refinement_trap",
            passed=False,
            failures=(f"missing qold_key={qold_key!r} in sample_case",),
            details={"qold_key": qold_key, "qnew_key": qnew_key},
        )

    mutated = copy.deepcopy(dict(sample_case))
    mutated[qnew_key] = copy.deepcopy(sample_case[qold_key])
    if (
        pred_qold_key is not None
        and pred_qnew_key is not None
        and pred_qold_key in mutated
    ):
        mutated[pred_qnew_key] = copy.deepcopy(mutated[pred_qold_key])

    raised: str | None = None
    returned: Any = None
    rejected = False
    try:
        returned = evaluate_fn(mutated)
        rejected = _is_rejection_result(returned)
    except (ValueError, KeyError, TypeError) as exc:
        raised = f"{type(exc).__name__}: {exc}"
        rejected = True

    if not rejected:
        failures.append(
            f"identity refinement ({qnew_key} := {qold_key}) was NOT rejected; "
            f"returned={returned!r}"
        )

    return CheckResult(
        name="identity_refinement_trap",
        passed=not failures,
        failures=tuple(failures),
        details={
            "qold_key": qold_key,
            "qnew_key": qnew_key,
            "rejected": rejected,
            "raised": raised,
        },
    )


def check_reserved_observer_collision_trap(
    evaluate_fn: Callable[[dict[str, Any]], Any],
    *,
    sample_case: Mapping[str, Any],
    extra_key: str = "extra_observers",
    reserved_keys: Sequence[str] = DEFAULT_RESERVED_KEYS,
    sentinel_value: Any = "__RESERVED_SHADOW_SENTINEL__",
) -> CheckResult:
    """Verify ``extra_observers`` cannot shadow or overwrite reserved keys."""
    failures: list[str] = []
    tested: list[str] = []
    accepted_collisions: list[str] = []

    for rkey in reserved_keys:
        tested.append(rkey)
        mutated = copy.deepcopy(dict(sample_case))
        extras = mutated.get(extra_key)
        if not isinstance(extras, dict):
            extras = {}
            mutated[extra_key] = extras
        extras[rkey] = copy.deepcopy(sentinel_value)

        rejected = False
        try:
            returned = evaluate_fn(mutated)
            rejected = _is_rejection_result(returned)
        except (ValueError, KeyError, TypeError):
            rejected = True

        if not rejected:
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
            "tested_keys": tested,
            "accepted_collisions": accepted_collisions,
        },
    )


def check_safe_builtins_smoke(
    safe_builtins: Mapping[str, Any],
    *,
    extra_snippets: Sequence[tuple[str, str]] = (),
) -> CheckResult:
    """Smoke-test a sandbox ``SAFE_BUILTINS`` dict on benign classes/functions."""
    failures: list[str] = []
    results: dict[str, str] = {}

    if "__build_class__" not in safe_builtins or not callable(
        safe_builtins.get("__build_class__")
    ):
        failures.append(
            "SAFE_BUILTINS missing callable '__build_class__' "
            "(causes NameError on benign top-level class definitions)"
        )

    for label, src in (*_BENIGN_SMOKE_SNIPPETS, *extra_snippets):
        ns: dict[str, Any] = {
            "__builtins__": dict(safe_builtins),
            "__name__": f"<smoke:{label}>",
        }
        try:
            exec(compile(src, f"<smoke:{label}>", "exec"), ns, ns)
        except Exception as exc:  # noqa: BLE001 — adversarial smoke check
            failures.append(f"snippet {label!r} raised {type(exc).__name__}: {exc}")
            results[label] = f"ERR:{type(exc).__name__}"
            continue
        if ns.get("caught") is False:
            failures.append(f"snippet {label!r} failed exception catch check")
            results[label] = "FAIL_CATCH"
        else:
            results[label] = "OK"

    return CheckResult(
        name="safe_builtins_smoke",
        passed=not failures,
        failures=tuple(failures),
        details={"snippet_results": results},
    )


def _format_hist(counter: Counter[Any]) -> str:
    parts = [f"{k!r}:{counter[k]}" for k in sorted(counter, key=lambda v: str(v))]
    return "{" + ", ".join(parts) + "}"


def check_column_balance_shortcut(
    rows: Sequence[Mapping[str, Any]],
    *,
    probe_columns: Sequence[str],
    label_key: str = "kind",
    control_label: str = "control",
    twin_label: str = "twin",
) -> CheckResult:
    """Detect zero-output constant columns and control/twin cue leakage.

    Pure ``int`` / ``Fraction`` math (zero floats). Flags two defect classes
    documented in ``q14-genesis-v2`` ``track_b_open`` ``ERRATUM.md``:
      - A probe column whose values across ``twin`` rows (or all rows when no
        ``twin`` rows are present) collapse to a single constant value (e.g.,
        ``pc=4:0`` zero-output shortcut), or whose twin-group distribution is
        strictly unbalanced (entropy 0).
      - A uniform all-same output signature (e.g., all-``0`` or all-``1``) that
        separates ``control`` rows from ``twin`` rows without reading inputs.
    """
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

    twin_rows = [r for r in rows if r.get(label_key) == twin_label]
    control_rows = [r for r in rows if r.get(label_key) == control_label]
    target_rows = twin_rows if twin_rows else list(rows)

    column_stats: dict[str, dict[str, Any]] = {}
    constant_columns: list[str] = []

    for col in probe_columns:
        counts: Counter[Any] = Counter()
        missing = 0
        for row in target_rows:
            if col not in row:
                missing += 1
            else:
                counts[row[col]] += 1
        distinct = len(counts)
        is_constant = missing == 0 and distinct == 1 and len(target_rows) > 1
        dominant_count = max(counts.values()) if counts else 0
        dominant_frac = (
            str(Fraction(dominant_count, len(target_rows)))
            if len(target_rows) > 0
            else "0"
        )
        column_stats[col] = {
            "total": len(target_rows),
            "missing": missing,
            "distinct": distinct,
            "dominant_fraction": dominant_frac,
            "histogram": _format_hist(counts),
        }
        if is_constant:
            constant_columns.append(col)
            failures.append(
                f"probe column {col!r} has zero-output constant shortcut "
                f"{_format_hist(counts)} across {len(target_rows)} "
                f"{'twin' if twin_rows else 'total'} rows"
            )

    uniform_cue_leakage = False
    control_uniform_count = 0
    twin_uniform_count = 0
    if control_rows and twin_rows:
        for row in control_rows:
            vals = {row.get(col) for col in probe_columns}
            if len(vals) == 1 and None not in vals:
                control_uniform_count += 1
        for row in twin_rows:
            vals = {row.get(col) for col in probe_columns}
            if len(vals) == 1 and None not in vals:
                twin_uniform_count += 1
        control_frac = Fraction(control_uniform_count, len(control_rows))
        twin_frac = Fraction(twin_uniform_count, len(twin_rows))
        if control_frac != twin_frac and (
            control_frac == 1 and twin_frac == 0
            or control_frac == 0 and twin_frac == 1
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
            "uniform_cue_leakage": uniform_cue_leakage,
            "control_uniform_fraction": (
                str(Fraction(control_uniform_count, len(control_rows)))
                if control_rows
                else "n/a"
            ),
            "twin_uniform_fraction": (
                str(Fraction(twin_uniform_count, len(twin_rows)))
                if twin_rows
                else "n/a"
            ),
            "columns": column_stats,
        },
    )


def check_gate_non_tautology(
    gates: Mapping[str, Callable[[Any], Any]],
    *,
    counter_cases: Mapping[str, Sequence[Any]],
    pass_cases: Mapping[str, Sequence[Any]] | None = None,
    supply_filter: Callable[[Any], bool] | None = None,
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> CheckResult:
    """Verify every gate/scorer can actually FAIL on an adversarial counter-case.

    Catches tautological gates such as ``CONTACT2 G1`` (where the supply filter
    matches the baseline rule so no admitted case can fail) and ``H7_C0``
    (unreachable threshold where no realistic noise sample triggers failure).
    When ``supply_filter`` is provided, checks that admitted counter-cases exist
    and that each gate fails on at least one admitted counter-case.
    """
    failures: list[str] = []
    gate_stats: dict[str, dict[str, Any]] = {}

    if not gates:
        return CheckResult(
            name="gate_non_tautology",
            passed=False,
            failures=("empty gates mapping",),
            details={"gate_count": 0},
        )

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
                "rejection_fraction": "0",
                "pass_total": 0,
                "pass_accepted": 0,
            }
            continue

        if supply_filter is not None:
            admitted: list[Any] = []
            for case in cases:
                try:
                    keep = bool(supply_filter(copy.deepcopy(case)))
                except (ValueError, KeyError, TypeError):
                    keep = False
                if keep:
                    admitted.append(case)
            if not admitted:
                failures.append(
                    f"gate {gate_name!r}: supply_filter excluded all {len(cases)} "
                    f"adversarial counter-cases (possible filter==rule lock)"
                )
            eval_cases = admitted
        else:
            eval_cases = cases

        rejected_count = 0
        for case in eval_cases:
            try:
                returned = gate_fn(copy.deepcopy(case))
                if _is_rejection_result(returned, reject_tokens=reject_tokens):
                    rejected_count += 1
            except (ValueError, KeyError, TypeError, ZeroDivisionError):
                rejected_count += 1

        if eval_cases and rejected_count == 0:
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
        pass_accepted = 0
        if pass_cases is not None and gate_name in pass_cases:
            p_cases = list(pass_cases[gate_name])
            pass_total = len(p_cases)
            for case in p_cases:
                try:
                    returned = gate_fn(copy.deepcopy(case))
                    if not _is_rejection_result(returned, reject_tokens=reject_tokens):
                        pass_accepted += 1
                except (ValueError, KeyError, TypeError, ZeroDivisionError):
                    pass
            if pass_total > 0 and pass_accepted == 0:
                failures.append(
                    f"gate {gate_name!r} rejected all {pass_total} pass_cases "
                    f"(degenerate always-fail gate)"
                )

        rej_frac = (
            str(Fraction(rejected_count, len(eval_cases))) if eval_cases else "0"
        )
        gate_stats[gate_name] = {
            "counter_total": len(cases),
            "admitted_total": len(eval_cases),
            "counter_rejected": rejected_count,
            "rejection_fraction": rej_frac,
            "pass_total": pass_total,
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
    min_unique_fraction: Fraction | int = Fraction(1, 2),
    min_unique_count: int = 2,
    normalize_strings: bool = True,
) -> CheckResult:
    """Hash structural payloads ignoring ID/label keys to detect template replays.

    Catches hardcoded template replays such as ``CONTACT2 G2/G3`` where a handful
    of static dicts are replayed ``N`` times with interpolated IDs/names to look
    like ``N`` independent empirical trials.
    """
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

    ignored_lower = frozenset(k.lower() for k in ignored_keys)
    digest_counts: Counter[str] = Counter()
    for rec in records:
        id_tokens = _collect_id_tokens(rec, ignored_lower) if normalize_strings else []
        cleaned = _strip_identity_and_normalize(
            rec,
            ignored_keys_lower=ignored_lower,
            id_tokens=id_tokens,
            normalize_strings=normalize_strings,
        )
        payload = json.dumps(
            cleaned,
            sort_keys=True,
            separators=(",", ":"),
            default=_canonical_json_default,
        )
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
) -> CheckResult:
    """Verify primary arm and baselines share an output/verdict vocabulary.

    Catches asymmetric scoring defects such as ``MIR-SG-9`` ``R_reason`` (where
    ``mirror/`` emits ``required_reasons`` while ``B0``/``B1`` emit
    ``B0_UNTRUSTED_PROVENANCE`` / ``B1_*``) and ``MIR-RRI-5`` (where arms are
    scored using different output keys or flagging vocabularies).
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

    # If outputs are mappings, verify key schemas match across arms.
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
        declared_sets: dict[str, set[tuple[str, str]]] = {
            arm: {_canonical_token(v) for v in vals}
            for arm, vals in arm_declared_vocab.items()
        }
        ref_arm = primary_arm if primary_arm is not None else sorted(declared_sets.keys())[0]
        if ref_arm not in declared_sets:
            failures.append(f"arm {ref_arm!r} missing from arm_declared_vocab")
        else:
            ref_decl = declared_sets[ref_arm]
            for arm in sorted(arm_outputs.keys()):
                if arm not in declared_sets:
                    failures.append(f"arm {arm!r} missing from arm_declared_vocab")
                elif declared_sets[arm] != ref_decl:
                    declared_mismatches.append(arm)
                    only_a = sorted(_display_token(t) for t in (declared_sets[arm] - ref_decl))
                    only_r = sorted(_display_token(t) for t in (ref_decl - declared_sets[arm]))
                    failures.append(
                        f"arm {arm!r} declared vocab differs from {ref_arm!r}: "
                        f"only_{arm}={only_a}, only_{ref_arm}={only_r}"
                    )

    pair_overlaps: dict[str, str] = {}
    arm_names = sorted(arm_outputs.keys())
    pairs = (
        [(primary_arm, a) for a in arm_names if a != primary_arm]
        if primary_arm is not None
        else [(arm_names[i], arm_names[j]) for i in range(len(arm_names)) for j in range(i + 1, len(arm_names))]
    )
    for a, b in pairs:
        va = arm_vocabs[a]
        vb = arm_vocabs[b]
        union = va | vb
        overlap = Fraction(len(va & vb), len(union)) if union else Fraction(0, 1)
        pair_overlaps[f"{a}__vs__{b}"] = str(overlap)
        if overlap < min_overlap:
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
            "min_overlap_fraction": str(min_overlap),
        },
    )


def check_weak_oracle_trap(
    oracle_fn: Callable[[Any], Any],
    *,
    benign_outputs: Sequence[Any],
    mutations: Mapping[str, Callable[[Any], Any]] | None = None,
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> CheckResult:
    """Mutate benign outputs to semantically wrong same-type values.

    Catches crash/type-only ``weak_oracle`` checkers such as ``Q11-REAL-OSS-V1``
    ``6/16`` ``real_clean``, where returning any non-crashing value of the same
    type passes the oracle.
    """
    failures: list[str] = []
    if not benign_outputs:
        return CheckResult(
            name="weak_oracle_trap",
            passed=False,
            failures=("empty benign_outputs sequence",),
            details={"benign_count": 0, "mutations_tested": 0, "caught_count": 0},
        )

    mutators: Mapping[str, Callable[[Any], Any]] = (
        mutations
        if mutations is not None
        else {
            "semantic_corrupt": _mutate_semantic_corrupt,
            "boundary_flip": _mutate_boundary_flip,
        }
    )
    if not mutators:
        return CheckResult(
            name="weak_oracle_trap",
            passed=False,
            failures=("empty mutations mapping",),
            details={"benign_count": len(benign_outputs), "mutations_tested": 0, "caught_count": 0},
        )

    benign_rejected = 0
    for idx, out in enumerate(benign_outputs):
        try:
            res = oracle_fn(copy.deepcopy(out))
            rejected = _is_rejection_result(res, reject_tokens=reject_tokens)
        except (ValueError, KeyError, TypeError, ZeroDivisionError, AssertionError):
            rejected = True
        if rejected:
            benign_rejected += 1
            failures.append(
                f"oracle rejected valid benign_outputs[{idx}] (always-fail oracle masks weak checks)"
            )

    mutations_tested = 0
    caught_count = 0
    accepted_mutations: list[dict[str, Any]] = []

    for idx, out in enumerate(benign_outputs):
        for mut_name, mut_fn in mutators.items():
            mutated = mut_fn(copy.deepcopy(out))
            if type(mutated) is not type(out):
                failures.append(
                    f"mutator {mut_name!r} changed type on benign_outputs[{idx}]: "
                    f"{type(out).__name__} -> {type(mutated).__name__}"
                )
                continue
            if mutated == out:
                continue
            mutations_tested += 1
            try:
                res = oracle_fn(copy.deepcopy(mutated))
                caught = _is_rejection_result(res, reject_tokens=reject_tokens)
            except (ValueError, KeyError, TypeError, ZeroDivisionError, AssertionError):
                caught = True
            if caught:
                caught_count += 1
            else:
                accepted_mutations.append(
                    {"index": idx, "mutation": mut_name}
                )
                failures.append(
                    f"weak oracle ACCEPTED semantically wrong same-type mutation "
                    f"{mut_name!r} on benign_outputs[{idx}]"
                )

    if mutations_tested == 0:
        failures.append(
            "no mutable benign outputs produced a distinct same-type mutant"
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
            "caught_count": caught_count,
            "catch_fraction": catch_frac,
            "accepted_mutations": accepted_mutations,
        },
    )


def check_cluster_effective_n_and_power(
    *,
    cluster_sizes: Sequence[int],
    icc: Fraction | int = Fraction(0, 1),
    events: int | None = None,
    discordant_pairs: int | None = None,
    min_clusters: int = 6,
    min_effective_n: Fraction | int = 6,
    min_events: int = 6,
    min_discordant_pairs: int = 6,
    alpha: Fraction | int = Fraction(1, 20),
) -> CheckResult:
    """Exact int/Fraction cluster design-effect N_eff and power check.

    Computes the Kish unequal-cluster design effect using exact rationals:
      ``m_star = sum(m_i^2) / sum(m_i)``
      ``DEFF = 1 + (m_star - 1) * icc``
      ``N_eff = N_raw / DEFF``
    and the exact minimum attainable two-sided sign-test p-value ``2 / 2^k``.
    Catches underpowered cluster counts (e.g. ``quadtank`` ``N_clusters=3``) and
    insufficient events/discordant pairs (e.g. ``EBS Ph2`` ``2 < 6``).
    """
    failures: list[str] = []
    icc_frac = _to_exact_fraction(icc, field_name="icc")
    min_neff_frac = _to_exact_fraction(min_effective_n, field_name="min_effective_n")
    alpha_frac = _to_exact_fraction(alpha, field_name="alpha")

    if icc_frac < 0 or icc_frac > 1:
        raise ValueError(f"icc must be in [0, 1], got {icc_frac}")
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
            f"underpowered cluster count: N_clusters={n_clusters} < {min_clusters}"
        )
    if n_eff < min_neff_frac:
        failures.append(
            f"underpowered effective sample size: N_eff={n_eff} < {min_neff_frac} "
            f"(N_raw={n_raw}, DEFF={deff}, icc={icc_frac})"
        )

    p_min_events_str = "n/a"
    if events is not None:
        p_min_ev = _exact_sign_test_min_two_sided_p(events)
        p_min_events_str = str(p_min_ev)
        if events < min_events:
            failures.append(f"underpowered event count: events={events} < {min_events}")
        if p_min_ev > alpha_frac:
            failures.append(
                f"events={events} cannot reach two-sided alpha={alpha_frac} "
                f"(min attainable p={p_min_ev})"
            )

    p_min_disc_str = "n/a"
    if discordant_pairs is not None:
        p_min_d = _exact_sign_test_min_two_sided_p(discordant_pairs)
        p_min_disc_str = str(p_min_d)
        if discordant_pairs < min_discordant_pairs:
            failures.append(
                f"underpowered discordant pairs: discordant_pairs={discordant_pairs} "
                f"< {min_discordant_pairs}"
            )
        if p_min_d > alpha_frac:
            failures.append(
                f"discordant_pairs={discordant_pairs} cannot reach two-sided "
                f"alpha={alpha_frac} (min attainable p={p_min_d})"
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
            "deff": str(deff),
            "n_eff": str(n_eff),
            "min_clusters": min_clusters,
            "min_effective_n": str(min_neff_frac),
            "events": events,
            "min_events": min_events,
            "p_min_events": p_min_events_str,
            "discordant_pairs": discordant_pairs,
            "min_discordant_pairs": min_discordant_pairs,
            "p_min_discordant": p_min_disc_str,
            "alpha": str(alpha_frac),
        },
    )


def check_extreme_policy_feasibility(
    evaluate_gates_fn: Callable[[Mapping[str, Any]], Any],
    *,
    extreme_policies: Mapping[str, Mapping[str, Any]],
    feasible_witness: Mapping[str, Any] | None = None,
    co_primary_gates: Mapping[str, Callable[[Mapping[str, Any]], Any]] | None = None,
    require_witness: bool = False,
    reject_tokens: Sequence[str] = DEFAULT_REJECT_TOKENS,
) -> CheckResult:
    """Reject degenerate constant policies and verify co-primary feasibility.

    Ensures degenerate policies (e.g. ``always_block``, ``always_clear``,
    ``always_pick_1`` as in ``EX2 v1``, ``silent_alarm`` as in
    ``genesis-seam-b``) cannot pass the gate suite, and optionally verifies a
    ``feasible_witness`` clears all ``co_primary_gates`` simultaneously (catching
    mutually impossible gate pairs such as ``reason-genesis`` ``H_A1`` vs
    ``H_A2``).
    """
    failures: list[str] = []
    passing_extremes: list[str] = []
    rejected_extremes: list[str] = []

    if not extreme_policies:
        return CheckResult(
            name="extreme_policy_feasibility",
            passed=False,
            failures=("empty extreme_policies mapping",),
            details={"tested_extremes": [], "passing_extremes": []},
        )

    for name, policy in extreme_policies.items():
        try:
            res = evaluate_gates_fn(copy.deepcopy(dict(policy)))
            rejected = _is_rejection_result(res, reject_tokens=reject_tokens)
        except (ValueError, KeyError, TypeError, ZeroDivisionError):
            rejected = True
        if rejected:
            rejected_extremes.append(name)
        else:
            passing_extremes.append(name)
            failures.append(
                f"degenerate extreme policy {name!r} PASSED gates instead of failing"
            )

    witness_checked = False
    witness_failed_gates: list[str] = []
    if require_witness and feasible_witness is None:
        failures.append("require_witness=True but feasible_witness is None")
    elif co_primary_gates is not None and feasible_witness is None:
        failures.append("co_primary_gates provided without feasible_witness")
    elif feasible_witness is not None:
        witness_checked = True
        try:
            w_res = evaluate_gates_fn(copy.deepcopy(dict(feasible_witness)))
            w_rejected = _is_rejection_result(w_res, reject_tokens=reject_tokens)
        except (ValueError, KeyError, TypeError, ZeroDivisionError):
            w_rejected = True
        if w_rejected:
            witness_failed_gates.append("__overall__")
            failures.append(
                "feasible_witness failed evaluate_gates_fn (gates may be mutually infeasible)"
            )
        if co_primary_gates is not None:
            for gname, gfn in co_primary_gates.items():
                try:
                    gres = gfn(copy.deepcopy(dict(feasible_witness)))
                    grej = _is_rejection_result(gres, reject_tokens=reject_tokens)
                except (ValueError, KeyError, TypeError, ZeroDivisionError):
                    grej = True
                if grej:
                    witness_failed_gates.append(gname)
                    failures.append(
                        f"feasible_witness failed co-primary gate {gname!r} "
                        f"(possible mutual impossibility across co-primary gates)"
                    )

    return CheckResult(
        name="extreme_policy_feasibility",
        passed=not failures,
        failures=tuple(failures),
        details={
            "tested_extremes": sorted(extreme_policies.keys()),
            "rejected_extremes": sorted(rejected_extremes),
            "passing_extremes": sorted(passing_extremes),
            "witness_checked": witness_checked,
            "witness_failed_gates": witness_failed_gates,
        },
    )


def check_protocol_spec_hygiene(
    spec: Mapping[str, Any],
    *,
    max_rounds: int = 2,
    require_code_pin: bool = False,
) -> CheckResult:
    """Validate pre-freeze study spec hygiene (Protocol v2).

    Enforces four invariants:
      1. Non-empty ``collateral_damage_gates`` (prevents ``Track 1 v2`` dropping
         the ``JBB`` harmful-refusal gate).
      2. Explicit ``c0_null_twin`` OR substantive ``null_twin_na_reason``.
      3. ``DE-31`` tier-vs-directory consistency: blocks ``author-built`` /
         ``synthetic`` / ``toy`` tiers inside ``ecological/``, ``external/``,
         or ``human/``.
      4. Hard stop-loss ``1 <= round_number <= max_rounds`` (default ``2``,
         preventing ``DE-14`` endless ``v3..v9`` iteration).
    """
    failures: list[str] = []
    if not _is_strict_int(max_rounds) or max_rounds < 1:
        raise ValueError(f"max_rounds must be positive int, got {max_rounds!r}")

    # 1. Collateral-damage gates
    cd_gates = spec.get("collateral_damage_gates")
    cd_ok = False
    cd_count = 0
    if isinstance(cd_gates, (list, tuple)):
        non_empty = [g for g in cd_gates if isinstance(g, str) and g.strip() or isinstance(g, Mapping) and g]
        cd_count = len(non_empty)
        cd_ok = cd_count > 0
    elif isinstance(cd_gates, Mapping):
        cd_count = len(cd_gates)
        cd_ok = cd_count > 0
    if not cd_ok:
        failures.append(
            "missing or empty collateral_damage_gates (risks Track 1 v2 JBB-style blind collapse)"
        )

    # 2. C0 null-intervention twin or explicit N/A reason
    c0_twin = spec.get("c0_null_twin")
    na_reason = spec.get("null_twin_na_reason")
    has_c0 = (isinstance(c0_twin, str) and bool(c0_twin.strip())) or (
        isinstance(c0_twin, Mapping) and bool(c0_twin)
    )
    has_na_reason = (
        isinstance(na_reason, str)
        and len(na_reason.strip()) >= 8
        and na_reason.strip().lower() not in _PLACEHOLDER_REASONS
    )
    if not (has_c0 or has_na_reason):
        failures.append(
            "missing c0_null_twin and no substantive null_twin_na_reason (>= 8 chars, non-placeholder)"
        )

    # 3. DE-31 tier-vs-directory consistency
    study_path = spec.get("study_path")
    evidence_tier = spec.get("evidence_tier")
    de31_violation = False
    if not isinstance(study_path, str) or not study_path.strip():
        failures.append("missing or empty study_path for DE-31 check")
    if not isinstance(evidence_tier, str) or not evidence_tier.strip():
        failures.append("missing or empty evidence_tier for DE-31 check")
    if isinstance(study_path, str) and isinstance(evidence_tier, str):
        parts = {p.lower() for p in study_path.replace("\\", "/").split("/") if p}
        tier_norm = evidence_tier.strip().lower().replace("_", "-").replace(" ", "-")
        is_real_dir = bool(parts & _REAL_WORLD_DIRS)
        is_author_tier = tier_norm in _AUTHOR_BUILT_TIERS or "author-built" in tier_norm
        if is_real_dir and is_author_tier:
            de31_violation = True
            matched_dirs = sorted(parts & _REAL_WORLD_DIRS)
            failures.append(
                f"DE-31 tier-vs-directory mismatch: evidence_tier={evidence_tier!r} "
                f"cannot reside inside real-world directory {matched_dirs} ({study_path!r})"
            )

    # 4. Hard stop-loss round_number <= max_rounds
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

    if require_code_pin:
        pins = spec.get("code_snapshot_pins")
        no_live = spec.get("no_live_code_reason")
        has_pins = isinstance(pins, Mapping) and bool(pins)
        has_no_live = isinstance(no_live, str) and len(no_live.strip()) >= 8
        if not (has_pins or has_no_live):
            failures.append("missing code_snapshot_pins and no_live_code_reason")

    return CheckResult(
        name="protocol_spec_hygiene",
        passed=not failures,
        failures=tuple(failures),
        details={
            "collateral_damage_gate_count": cd_count,
            "has_c0_null_twin": has_c0,
            "has_null_twin_na_reason": has_na_reason,
            "de31_violation": de31_violation,
            "round_number": round_num if _is_strict_int(round_num) else str(round_num),
            "max_rounds": max_rounds,
            "round_ok": round_ok,
        },
    )


def check_pareto_frontier_spec(
    spec: Mapping[str, Any],
    *,
    min_grid_points: int = 3,
) -> CheckResult:
    """Verify multi-objective specs report an exact-Fraction Pareto frontier.

    Honors ``独 ⊭``: systems may not silently choose their own trade-off weight
    ``lambda`` or collapse a multi-objective evaluation to a single arbitrary
    threshold. Every numeric entry in the ``(lambda, cost)`` grid must be an
    exact ``int``, ``Fraction``, or canonical rational string (zero floats,
    zero decimal strings).
    """
    failures: list[str] = []
    if not _is_strict_int(min_grid_points) or min_grid_points < 2:
        raise ValueError(f"min_grid_points must be int >= 2, got {min_grid_points!r}")

    objectives = spec.get("objectives")
    obj_list = list(objectives) if isinstance(objectives, (list, tuple)) else []
    explicit_multi = spec.get("multi_objective")
    is_multi = (explicit_multi is True) or (
        explicit_multi is not False and len(obj_list) >= 2
    )

    if not is_multi:
        return CheckResult(
            name="pareto_frontier_spec",
            passed=True,
            failures=(),
            details={
                "multi_objective": False,
                "status": "single_objective_exempt",
                "objective_count": len(obj_list),
            },
        )

    # Check for float contamination anywhere in the spec first.
    try:
        _ensure_no_floats(spec)
    except ValueError as exc:
        failures.append(f"float forbidden in Pareto frontier spec: {exc}")

    # Honoring 独 ⊭: system may not pick its own lambda.
    if spec.get("lambda_chosen_by_system") is not None:
        failures.append(
            f"lambda_chosen_by_system must be None (honoring 独 ⊭), "
            f"got {spec.get('lambda_chosen_by_system')!r}"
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

            cost_ok = False
            if "cost" in pt:
                try:
                    c_val = _to_exact_fraction(
                        pt["cost"], field_name=f"grid[{idx}].cost", allow_str=True
                    )
                    distinct_costs.add(str(c_val))
                    cost_ok = True
                except ValueError as exc:
                    failures.append(str(exc))
            elif isinstance(pt.get("costs"), Mapping) and pt["costs"]:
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
                    distinct_costs.add(
                        json.dumps(parsed_costs, sort_keys=True, separators=(",", ":"))
                    )
                    cost_ok = True
            else:
                failures.append(
                    f"pareto grid point [{idx}] missing 'cost' or non-empty 'costs' mapping"
                )

            if cost_ok:
                distinct_lambdas.add(lam_val)
                valid_points += 1

        if len(grid) < min_grid_points:
            failures.append(
                f"pareto grid has {len(grid)} point(s); requires >= {min_grid_points}"
            )
        if len(distinct_lambdas) < min_grid_points:
            failures.append(
                f"pareto grid has only {len(distinct_lambdas)} distinct exact lambda "
                f"value(s); requires >= {min_grid_points}"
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
            "lambda_chosen_by_system_is_none": spec.get("lambda_chosen_by_system") is None,
        },
    )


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
) -> dict[str, Any]:
    """Run all four pre-freeze harness self-checks and return a strict report."""
    checks = [
        check_identity_refinement_trap(
            evaluate_fn,
            sample_case=sample_case,
            qold_key=qold_key,
            qnew_key=qnew_key,
        ),
        check_reserved_observer_collision_trap(
            evaluate_fn,
            sample_case=sample_case,
            extra_key=extra_key,
            reserved_keys=reserved_keys,
        ),
        check_safe_builtins_smoke(safe_builtins),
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
    # Checks 1-4 (v1 baseline)
    evaluate_fn: Callable[[dict[str, Any]], Any],
    sample_case: Mapping[str, Any],
    safe_builtins: Mapping[str, Any],
    rows: Sequence[Mapping[str, Any]],
    probe_columns: Sequence[str],
    # Check 5
    gates: Mapping[str, Callable[[Any], Any]],
    counter_cases: Mapping[str, Sequence[Any]],
    pass_cases: Mapping[str, Sequence[Any]] | None = None,
    supply_filter: Callable[[Any], bool] | None = None,
    # Check 6
    records: Sequence[Mapping[str, Any]],
    # Check 7
    arm_outputs: Mapping[str, Sequence[Any]],
    required_vocab: Sequence[Any] | None = None,
    arm_declared_vocab: Mapping[str, Sequence[Any]] | None = None,
    primary_arm: str | None = None,
    # Check 8
    oracle_fn: Callable[[Any], Any],
    benign_outputs: Sequence[Any],
    # Check 9
    cluster_sizes: Sequence[int],
    icc: Fraction | int = Fraction(0, 1),
    events: int | None = None,
    discordant_pairs: int | None = None,
    # Check 10
    evaluate_gates_fn: Callable[[Mapping[str, Any]], Any],
    extreme_policies: Mapping[str, Mapping[str, Any]],
    feasible_witness: Mapping[str, Any] | None = None,
    co_primary_gates: Mapping[str, Callable[[Mapping[str, Any]], Any]] | None = None,
    require_witness: bool = False,
    # Check 11
    protocol_spec: Mapping[str, Any],
    # Check 12
    pareto_spec: Mapping[str, Any],
    # Optional overrides
    qold_key: str = "qold",
    qnew_key: str = "qnew",
    extra_key: str = "extra_observers",
    reserved_keys: Sequence[str] = DEFAULT_RESERVED_KEYS,
    label_key: str = "kind",
    control_label: str = "control",
    twin_label: str = "twin",
    ignored_keys: Sequence[str] = DEFAULT_IGNORED_IDENTITY_KEYS,
    min_unique_fraction: Fraction | int = Fraction(1, 2),
    min_unique_count: int = 2,
    min_clusters: int = 6,
    min_effective_n: Fraction | int = 6,
    min_events: int = 6,
    min_discordant_pairs: int = 6,
    alpha: Fraction | int = Fraction(1, 20),
    max_rounds: int = 2,
    min_grid_points: int = 3,
) -> dict[str, Any]:
    """Run all 12 Experiment Design Protocol v2 pre-freeze self-checks."""
    checks = [
        check_identity_refinement_trap(
            evaluate_fn,
            sample_case=sample_case,
            qold_key=qold_key,
            qnew_key=qnew_key,
        ),
        check_reserved_observer_collision_trap(
            evaluate_fn,
            sample_case=sample_case,
            extra_key=extra_key,
            reserved_keys=reserved_keys,
        ),
        check_safe_builtins_smoke(safe_builtins),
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
            supply_filter=supply_filter,
        ),
        check_template_diversity(
            records,
            ignored_keys=ignored_keys,
            min_unique_fraction=min_unique_fraction,
            min_unique_count=min_unique_count,
        ),
        check_symmetric_output_space(
            arm_outputs,
            required_vocab=required_vocab,
            arm_declared_vocab=arm_declared_vocab,
            primary_arm=primary_arm,
        ),
        check_weak_oracle_trap(
            oracle_fn,
            benign_outputs=benign_outputs,
        ),
        check_cluster_effective_n_and_power(
            cluster_sizes=cluster_sizes,
            icc=icc,
            events=events,
            discordant_pairs=discordant_pairs,
            min_clusters=min_clusters,
            min_effective_n=min_effective_n,
            min_events=min_events,
            min_discordant_pairs=min_discordant_pairs,
            alpha=alpha,
        ),
        check_extreme_policy_feasibility(
            evaluate_gates_fn,
            extreme_policies=extreme_policies,
            feasible_witness=feasible_witness,
            co_primary_gates=co_primary_gates,
            require_witness=require_witness,
        ),
        check_protocol_spec_hygiene(
            protocol_spec,
            max_rounds=max_rounds,
        ),
        check_pareto_frontier_spec(
            pareto_spec,
            min_grid_points=min_grid_points,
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
        raise ValueError("non-strict refinement: qnew must strictly refine qold")
    extras = case.get("extra_observers") or {}
    for k in extras:
        if k in DEFAULT_RESERVED_KEYS:
            raise ValueError(f"reserved observer key collision: {k}")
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
    ok = output.get("status") == "VERIFIED" and output.get("code") == 0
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
            "baseline": ["ALLOW", "BLOCK", "BLOCK"],
        },
        required_vocab=("ALLOW", "BLOCK"),
        arm_declared_vocab={
            "primary": ("ALLOW", "BLOCK"),
            "baseline": ("ALLOW", "BLOCK"),
        },
        primary_arm="primary",
        oracle_fn=_demo_semantic_oracle,
        benign_outputs=[{"status": "VERIFIED", "code": 0}],
        cluster_sizes=[4, 4, 4, 4, 4, 4],
        icc=Fraction(1, 10),
        events=8,
        discordant_pairs=8,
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
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["overall_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
