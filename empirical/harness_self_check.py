#!/usr/bin/env python3
"""Deterministic adversarial mutation self-checks for empirical harnesses.

Zero-dependency Python 3.11+ stdlib utility designed to catch C-class
evaluator, verifier, and corpus-shortcut defects BEFORE freezing an experiment
(see ``empirical/README.md`` step 4 pre-freeze dry-run gate).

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
"""

from __future__ import annotations

import argparse
import copy
import json
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Mapping, Sequence

SCHEMA = "empirical-harness-self-check/v1"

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
            _ensure_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            _ensure_no_floats(item, f"{path}[{i}]")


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


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic adversarial pre-freeze checks for empirical harnesses."
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run the built-in hardened demo fixture and print a JSON report.",
    )
    args = parser.parse_args(argv)
    if not args.self_test:
        parser.print_help()
        return 2

    report = run_all_checks(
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
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["overall_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
