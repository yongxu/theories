"""Untrusted S2 drafting bridge for M0 quad-keyed turns and float-free receipt inspection.

Pure Python 3 standard library only.
ZERO floating-point literals, ZERO `float` conversions, ZERO bare `assert` statements.

CRITICAL INVARIANT:
- This module operates strictly at untrusted `S2` drafting level (`untrusted_source: true`).
- Missing `cover`, `token`, `prior0`, or `alt` fields are NEVER guessed, synthesized, or
  backfilled; they remain `null` (`None`), appear in `missing_keys`, and keep
  `ready_for_s1: false`.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
from typing import Any, NoReturn, Sequence

SCHEMA_VERSION: str = "m0-quad-draft/v1"
QUAD_KEYS: tuple[str, ...] = ("cover", "token", "prior0", "alt")

_LABEL_TO_KEY: dict[str, str] = {
    "cover": "cover",
    "境": "cover",
    "token": "token",
    "claim": "token",
    "言": "token",
    "prior0": "prior0",
    "前设": "prior0",
    "alt": "alt",
    "异解": "alt",
}

_LABEL_LINE_RE = re.compile(
    r"^\s*(Cover|境|Token|Claim|言|Prior0|前设|Alt|异解)\s*[:：]\s*(.*)$",
    re.IGNORECASE,
)

_EXACT_RATIONAL_RE = re.compile(r"^-?\d+/[1-9]\d*$")
_ZERO_DENOM_RATIONAL_RE = re.compile(r"^-?\d+/0+$")


def _reject_float_token(raw: str) -> NoReturn:
    """Reject any JSON floating-point literal during parsing."""
    raise ValueError(f"Floating-point JSON literal forbidden: {raw!r}")


def _reject_constant_token(raw: str) -> NoReturn:
    """Reject non-finite JSON constants (NaN, Infinity, -Infinity)."""
    raise ValueError(f"Non-finite JSON constant forbidden: {raw!r}")


def _collect_exact_rationals(obj: Any, prefix: str = "") -> dict[str, str]:
    """Recursively collect exact rational string fields (e.g. '28000/2477')."""
    found: dict[str, str] = {}
    if isinstance(obj, dict):
        for key, value in obj.items():
            key_str = str(key)
            full_key = f"{prefix}.{key_str}" if prefix else key_str
            if isinstance(value, str):
                stripped = value.strip()
                if _ZERO_DENOM_RATIONAL_RE.fullmatch(stripped):
                    raise ValueError(
                        f"Zero-denominator rational forbidden at {full_key}: {stripped!r}"
                    )
                if _EXACT_RATIONAL_RE.fullmatch(stripped):
                    found[full_key] = stripped
            elif isinstance(value, (dict, list)):
                found.update(_collect_exact_rationals(value, full_key))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            full_key = f"{prefix}[{idx}]"
            if isinstance(item, str):
                stripped = item.strip()
                if _ZERO_DENOM_RATIONAL_RE.fullmatch(stripped):
                    raise ValueError(
                        f"Zero-denominator rational forbidden at {full_key}: {stripped!r}"
                    )
                if _EXACT_RATIONAL_RE.fullmatch(stripped):
                    found[full_key] = stripped
            elif isinstance(item, (dict, list)):
                found.update(_collect_exact_rationals(item, full_key))
    return found


def loads_strict_no_float(raw_json: str) -> dict[str, Any]:
    """Parse a JSON object strictly without allowing float or NaN/Infinity tokens."""
    if not isinstance(raw_json, str):
        raise TypeError("raw_json must be a str")
    parsed = json.loads(
        raw_json,
        parse_float=_reject_float_token,
        parse_constant=_reject_constant_token,
    )
    if not isinstance(parsed, dict):
        raise ValueError("Receipt JSON root must be a JSON object")
    return parsed


def inspect_receipt_json(path: str | Path) -> dict[str, Any]:
    """Read a receipt JSON strictly without float conversion and extract exact rationals."""
    receipt_path = Path(path)
    raw_text = receipt_path.read_text(encoding="utf-8")
    receipt = loads_strict_no_float(raw_text)
    exact_rationals = _collect_exact_rationals(receipt)
    return {
        "path": str(receipt_path),
        "schema": receipt.get("schema"),
        "float_free": True,
        "exact_rationals": exact_rationals,
        "receipt": receipt,
    }


def draft_m0_quad(text: str) -> dict[str, Any]:
    """Convert free prose or labeled lines into canonical 'm0-quad-draft/v1' JSON.

    Never guesses or fills in missing Cover/Prior0/Alt (or Token) values.
    Unlabeled non-empty prose maps solely to `token`, leaving `cover`, `prior0`,
    and `alt` as `None` (`null`).
    """
    if not isinstance(text, str):
        raise TypeError("text must be a str")

    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    stripped_all = normalized.strip()

    buckets: dict[str, list[str]] = {key: [] for key in QUAD_KEYS}
    saw_label = False
    current_key: str | None = None

    for line in normalized.split("\n"):
        match = _LABEL_LINE_RE.match(line)
        if match is not None:
            saw_label = True
            raw_label = match.group(1).lower()
            key = _LABEL_TO_KEY[raw_label]
            current_key = key
            value_part = match.group(2).strip()
            if value_part:
                buckets[key].append(value_part)
        elif saw_label and current_key is not None:
            continuation = line.strip()
            if continuation:
                buckets[current_key].append(continuation)

    fields: dict[str, str | None] = {key: None for key in QUAD_KEYS}
    if not saw_label:
        if stripped_all:
            fields["token"] = stripped_all
    else:
        for key in QUAD_KEYS:
            joined = "\n".join(buckets[key]).strip()
            fields[key] = joined if joined else None

    missing_keys = [key for key in QUAD_KEYS if fields[key] is None]
    ready_for_s1 = len(missing_keys) == 0

    return {
        "schema": SCHEMA_VERSION,
        "untrusted_source": True,
        "cover": fields["cover"],
        "token": fields["token"],
        "prior0": fields["prior0"],
        "alt": fields["alt"],
        "missing_keys": missing_keys,
        "ready_for_s1": ready_for_s1,
    }


def build_parser() -> argparse.ArgumentParser:
    """Construct the CLI argument parser for the M0 quad drafting bridge."""
    parser = argparse.ArgumentParser(
        prog="m0-draft-bridge",
        description=(
            "Untrusted S2 drafting bridge converting prose or labeled lines into "
            "m0-quad-draft/v1 JSON without guessing missing fields."
        ),
    )
    parser.add_argument(
        "source",
        nargs="?",
        default=None,
        help="Optional '-' to read draft text from stdin.",
    )
    parser.add_argument(
        "--text",
        default=None,
        help="Draft prose or labeled lines directly on the command line.",
    )
    parser.add_argument(
        "--file",
        default=None,
        help="Path to a UTF-8 draft text file, or '-' to read from stdin.",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit non-zero (code 2) after printing JSON when ready_for_s1 is false.",
    )
    parser.add_argument(
        "--pretty",
        action="store_true",
        help="Format JSON output with 2-space indentation instead of a single compact line.",
    )
    parser.add_argument(
        "--inspect-receipt",
        default=None,
        help="Inspect a receipt JSON file strictly without float conversion.",
    )
    return parser


def _resolve_draft_input(
    parser: argparse.ArgumentParser,
    args: argparse.Namespace,
) -> str:
    """Read draft input from --text, --file, '-' or stdin without mixing sources."""
    source_count = (
        (1 if args.text is not None else 0)
        + (1 if args.file is not None else 0)
        + (1 if args.source is not None else 0)
    )
    if source_count > 1:
        parser.error("Specify at most one of --text, --file, or positional '-'")

    if args.text is not None:
        return str(args.text)

    if args.file is not None:
        if args.file == "-":
            return sys.stdin.read()
        return Path(args.file).read_text(encoding="utf-8")

    if args.source is not None:
        if args.source != "-":
            parser.error(
                f"Unexpected positional argument {args.source!r}; use --file or '-' for stdin"
            )
        return sys.stdin.read()

    return sys.stdin.read()


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint for untrusted S2 M0 quad drafting and strict receipt inspection."""
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.inspect_receipt is not None:
        if args.text is not None or args.file is not None or args.source is not None:
            parser.error("--inspect-receipt cannot be combined with draft text inputs")
        try:
            inspection = inspect_receipt_json(args.inspect_receipt)
        except (OSError, ValueError, TypeError) as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1
        indent = 2 if args.pretty else None
        print(json.dumps(inspection, ensure_ascii=False, indent=indent))
        return 0

    try:
        raw_text = _resolve_draft_input(parser, args)
        draft = draft_m0_quad(raw_text)
    except (OSError, ValueError, TypeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    indent = 2 if args.pretty else None
    print(json.dumps(draft, ensure_ascii=False, indent=indent))

    if args.strict and not draft["ready_for_s1"]:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
