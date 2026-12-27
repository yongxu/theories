"""Shared pure-stdlib zero-float primitives for Open Mirror subpackages.

Pure Python 3.11+ standard library only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
from typing import Any

REPO_ROOT: Path = Path(__file__).resolve().parent.parent

_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")


def resolve_repo_root(repo_root: str | Path | None = None) -> Path:
    """Resolve an explicit repository root or return the canonical REPO_ROOT."""
    if repo_root is None:
        return REPO_ROOT
    return Path(repo_root).resolve()


def is_strict_int(val: Any) -> bool:
    """Return True iff `val` is an int and not a bool."""
    return isinstance(val, int) and not isinstance(val, bool)


def is_strict_bool(val: Any) -> bool:
    """Return True iff `val` is literally a bool."""
    return isinstance(val, bool)


def is_nonneg_int(val: Any) -> bool:
    """Return True iff `val` is a strict non-negative integer."""
    return isinstance(val, int) and not isinstance(val, bool) and val >= 0


def is_pos_int(val: Any) -> bool:
    """Return True iff `val` is a strict positive integer."""
    return isinstance(val, int) and not isinstance(val, bool) and val > 0


def is_nonempty_str(val: Any) -> bool:
    """Return True iff `val` is a non-empty, non-whitespace string."""
    return isinstance(val, str) and bool(val.strip())


def is_sha256_hex(val: Any) -> bool:
    """Return True iff `val` is a 64-character lowercase hex SHA-256 digest."""
    return isinstance(val, str) and bool(_SHA256_HEX_RE.fullmatch(val))


def is_sha256_hex_ci(val: Any) -> bool:
    """Return True iff `val` is a 64-character hex SHA-256 digest (case-insensitive)."""
    return isinstance(val, str) and bool(_SHA256_HEX_RE.fullmatch(val.lower()))


def require_nonneg_int(val: Any, label: str) -> int:
    """Validate and return a strict non-negative int, raising ValueError otherwise."""
    if not is_nonneg_int(val):
        raise ValueError(f"{label} must be a non-negative strict integer")
    return val


def require_strict_bool(val: Any, label: str) -> bool:
    """Validate and return a strict bool, raising ValueError otherwise."""
    if not isinstance(val, bool):
        raise ValueError(f"{label} must be a strict boolean")
    return val


def sha256_bytes(data: bytes) -> str:
    """Return lowercase hex SHA-256 digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    """Stream-hash a file and return its lowercase hex SHA-256 digest."""
    hasher = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(65536), b""):
            hasher.update(chunk)
    return hasher.hexdigest()


class FloatRejectionError(ValueError):
    """Raised when strict JSON parsing encounters a float or non-finite constant."""


def reject_float_token(raw: str) -> Any:
    """JSON `parse_float` hook that rejects floating-point numbers fail-closed."""
    raise FloatRejectionError(f"floating-point JSON value not permitted: {raw!r}")


def reject_constant_token(raw: str) -> Any:
    """JSON `parse_constant` hook that rejects NaN/Infinity tokens fail-closed."""
    raise FloatRejectionError(f"non-finite JSON constant not permitted: {raw!r}")


def loads_strict_no_float(raw_json: str) -> dict[str, Any]:
    """Parse a strict JSON object with zero floats and zero non-finite constants."""
    if not isinstance(raw_json, str):
        raise ValueError("JSON input must be a string")
    parsed = json.loads(
        raw_json,
        parse_float=reject_float_token,
        parse_constant=reject_constant_token,
    )
    if not isinstance(parsed, dict):
        raise ValueError("JSON root must be an object")
    return parsed


def canonical_json(obj: Any) -> str:
    """Render deterministic compact canonical JSON (sorted keys, UTF-8 safe, no NaN/Inf)."""
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    )


def contains_float(obj: Any) -> bool:
    """Return True if any nested value in `obj` is a float."""
    if isinstance(obj, float):
        return True
    if isinstance(obj, Mapping):
        return any(contains_float(k) or contains_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple, set, frozenset)):
        return any(contains_float(item) for item in obj)
    return False


def check_no_floats(value: Any, path: str = "$") -> None:
    """Raise ValueError if any float appears anywhere inside `value`."""
    if isinstance(value, float):
        raise ValueError(f"floating-point value forbidden at {path}: {value!r}")
    if isinstance(value, Mapping):
        for k, v in value.items():
            check_no_floats(k, f"{path}.<key:{k!r}>")
            check_no_floats(v, f"{path}.{k}")
    elif isinstance(value, (list, tuple)):
        for idx, item in enumerate(value):
            check_no_floats(item, f"{path}[{idx}]")
    elif isinstance(value, (set, frozenset)):
        for item in value:
            check_no_floats(item, f"{path}{{elem}}")


def fraction_to_dict(frac: Fraction) -> dict[str, Any]:
    """Serialize an exact Fraction without floats."""
    return {
        "numerator": frac.numerator,
        "denominator": frac.denominator,
        "exact": f"{frac.numerator}/{frac.denominator}",
    }


__all__ = [
    "FloatRejectionError",
    "REPO_ROOT",
    "canonical_json",
    "check_no_floats",
    "contains_float",
    "fraction_to_dict",
    "is_nonempty_str",
    "is_nonneg_int",
    "is_pos_int",
    "is_sha256_hex",
    "is_sha256_hex_ci",
    "is_strict_bool",
    "is_strict_int",
    "loads_strict_no_float",
    "reject_constant_token",
    "reject_float_token",
    "require_nonneg_int",
    "require_strict_bool",
    "resolve_repo_root",
    "sha256_bytes",
    "sha256_file",
]
