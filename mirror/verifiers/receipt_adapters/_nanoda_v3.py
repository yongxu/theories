"""Nanoda v3 strict module & bundle receipt validator."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

from mirror._shared import REPO_ROOT
from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.verifiers.second_checker import (
    STANDARD_LEAN_AXIOMS,
    _lean_code_lines,
)


NANODA_V3_MODULE_SCHEMA = "open-mirror-nanoda-module-receipt/v3"
NANODA_V3_BUNDLE_SCHEMA = "open-mirror-nanoda-module-receipts/v3"
# v3 failure codes that contradict a receipt: it disagrees with disk, with its own bundle digest,
# or with a rule it must keep. Shared with evidence_packet and claim_check so that none of them
# falls through to a merely "unverified" standing.
NANODA_V3_CONTRADICTED_REASON_CODES: frozenset[str] = frozenset({
    "SOURCE_SHA256_MISMATCH",
    "CLOSURE_SHA256_MISMATCH",
    "CLOSURE_MODULES_MISMATCH",
    "BUNDLE_DIGEST_TAMPERED",
    "MISSING_BUNDLE_DIGEST",
    "DUPLICATE_MODULE_IN_BUNDLE",
    "IMPORT_ONLY_NOT_BARREL",
    "BARREL_CLAIMED_VERIFIED",
    "IMPORT_ONLY_HAS_CHECKED_DECLARATIONS",
    "EMPTY_CHECKED_DECLARATIONS",
    "UNPERMITTED_OBSERVED_AXIOM",
    "RECEIPT_STATUS_NOT_PASS",
    "TARGET_MODULE_MISMATCH",
    "CLOSURE_FILE_MISSING",
    "SOURCE_PATH_ESCAPE",
    "SOURCE_FILE_MISSING",
    "CLOSURE_READER_UNAVAILABLE",
    "INVALID_CLOSURE_MODULE_NAME",
})
_V3_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
_V3_MOD_PART_RE = re.compile(r"^[A-Za-z0-9_]+$")
_V3_SUCCESS_STATUSES: tuple[str, ...] = ("PASS", "OK", "VERIFIED")
_V3_REQUIRED_ENTRY_KEYS: tuple[str, ...] = (
    "module",
    "source_sha256",
    "closure_sha256",
    "export_sha256",
    "status",
    "checked_declarations",
    "axioms",
)
# A re-export barrel has no proof object: nanoda checks nothing, so no export, count or axioms.
_V3_IMPORT_ONLY_REQUIRED_KEYS: tuple[str, ...] = (
    "module",
    "source_sha256",
    "closure_sha256",
    "status",
)


_V3_MAX_JSON_DEPTH = 64


def _v3_contains_float(
    val: Any,
    _active: set[int] | None = None,
    _depth: int = 0,
) -> bool:
    if isinstance(val, float):
        return True
    if isinstance(val, (Mapping, list, tuple)):
        if _depth > _V3_MAX_JSON_DEPTH:
            raise ValueError("MAX_DEPTH_EXCEEDED")
        active = set() if _active is None else _active
        obj_id = id(val)
        if obj_id in active:
            raise ValueError("CYCLIC_CONTAINER")
        active.add(obj_id)
        try:
            if isinstance(val, Mapping):
                return any(
                    _v3_contains_float(k, active, _depth + 1)
                    or _v3_contains_float(v, active, _depth + 1)
                    for k, v in val.items()
                )
            return any(_v3_contains_float(item, active, _depth + 1) for item in val)
        finally:
            active.discard(obj_id)
    return False


def _v3_is_sha256_hex(val: Any) -> bool:
    return isinstance(val, str) and bool(_V3_SHA256_HEX_RE.fullmatch(val))


def _v3_is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and bool(val.strip())


def _v3_is_import_only_status(val: Any) -> bool:
    return isinstance(val, str) and val.strip().upper() == "IMPORT_ONLY"


def _v3_module_to_rel_path(module_name: str) -> str | None:
    if not module_name.startswith("Dao."):
        return None
    parts = module_name.split(".")
    if any(not p or not _V3_MOD_PART_RE.fullmatch(p) for p in parts):
        return None
    return "formal/" + "/".join(parts) + ".lean"


def _v3_normalize_json_value(
    val: Any,
    _active: set[int] | None = None,
    _depth: int = 0,
) -> Any:
    """Recursively normalize `Mapping` / sequence values to plain JSON containers.

    Raises `ValueError("FLOAT_REJECTED")` on floats, `ValueError("CYCLIC_CONTAINER")` on
    reference cycles, `ValueError("MAX_DEPTH_EXCEEDED")` beyond `_V3_MAX_JSON_DEPTH`,
    `UnicodeEncodeError` on unpaired surrogates, and `ValueError("UNSUPPORTED_CONTAINER")`
    on non-JSON types or non-string mapping keys.
    """
    if isinstance(val, float):
        raise ValueError("FLOAT_REJECTED")
    if isinstance(val, str):
        val.encode("utf-8", errors="strict")
        return val
    if val is None or isinstance(val, (bool, int)):
        return val
    if isinstance(val, (Mapping, list, tuple)):
        if _depth > _V3_MAX_JSON_DEPTH:
            raise ValueError("MAX_DEPTH_EXCEEDED")
        active = set() if _active is None else _active
        obj_id = id(val)
        if obj_id in active:
            raise ValueError("CYCLIC_CONTAINER")
        active.add(obj_id)
        try:
            if isinstance(val, Mapping):
                out: dict[str, Any] = {}
                for k, v in val.items():
                    if not isinstance(k, str):
                        if isinstance(k, float):
                            raise ValueError("FLOAT_REJECTED")
                        raise ValueError("UNSUPPORTED_CONTAINER")
                    k.encode("utf-8", errors="strict")
                    out[k] = _v3_normalize_json_value(v, active, _depth + 1)
                return out
            return [_v3_normalize_json_value(item, active, _depth + 1) for item in val]
        finally:
            active.discard(obj_id)
    raise ValueError("UNSUPPORTED_CONTAINER")


def _v3_canonical_digest(obj: Mapping[str, Any]) -> str:
    payload = _v3_normalize_json_value(
        {k: v for k, v in obj.items() if k != "digest_sha256"}
    )
    text = json.dumps(
        payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
    )
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


# Same files, keys and digest as empirical/mirror/nanoda-receipts-v3/generate_receipts.py
# (`BUILD_INPUTS`, `Tree.binding`, `_digest`), so a receipt binds what it was built from.
_V3_BUILD_INPUTS: tuple[str, ...] = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")


class _V3ClosureError(Exception):
    """A file the receipt binds could not be read from disk; the receipt cannot be bound."""

    def __init__(self, reason_code: str, detail: str) -> None:
        super().__init__(detail)
        self.reason_code = reason_code
        self.detail = detail


def _v3_inside_root(root: Path, rel: str, missing_code: str) -> Path:
    """`root / rel` resolved, inside `root` and a regular file; else `_V3ClosureError`.

    A symlink loop or any other filesystem error counts as missing (`missing_code`).
    """
    try:
        path = (root / rel).resolve()
    except (OSError, RuntimeError) as exc:
        raise _V3ClosureError(missing_code, f"Cannot resolve {rel} ({exc}).") from None
    try:
        path.relative_to(root)
    except ValueError:
        raise _V3ClosureError(
            "SOURCE_PATH_ESCAPE", f"Resolved path escapes repo_root: {rel}."
        ) from None
    try:
        is_file = path.is_file()
    except (OSError, RuntimeError) as exc:
        raise _V3ClosureError(missing_code, f"Cannot stat {rel} ({exc}).") from None
    if not is_file:
        raise _V3ClosureError(missing_code, f"File missing on disk: {rel}.")
    return path


def _v3_read_bytes(path: Path, rel: str, missing_code: str) -> bytes:
    try:
        return path.read_bytes()
    except (OSError, RuntimeError) as exc:
        raise _V3ClosureError(missing_code, f"Cannot read {rel} ({exc}).") from None


def _v3_compute_closure(root: Path, module_name: str) -> tuple[list[str], str]:
    """(sorted Dao import closure of `module_name`, closure_sha256), read from `root`.

    Bit-for-bit the `closure_sha256` of `generate_receipts.py::Tree.binding()`: SHA-256 of the
    canonical JSON of {formal/<build input>: sha256, formal/Dao/...lean: sha256 for every module
    in the closure, the module itself included}. Raises `_V3ClosureError` (fail closed):
    `SOURCE_FILE_MISSING` for the module's own file, `CLOSURE_FILE_MISSING` for a build input or
    an imported module, `SOURCE_PATH_ESCAPE`, `INVALID_MODULE_NAME` (the module itself),
    `INVALID_CLOSURE_MODULE_NAME` (an import that has no file name here) or
    `CLOSURE_READER_UNAVAILABLE`.
    """
    # Same static reader as generate_receipts.py and mirror/second_checker.py; loaded from this
    # checkout, never from the receipt's root.
    try:
        from formal.scripts.lean_source import dao_imports
    except ImportError as exc:
        raise _V3ClosureError(
            "CLOSURE_READER_UNAVAILABLE", f"Cannot load formal.scripts.lean_source ({exc})."
        ) from None

    inputs: dict[str, str] = {}
    for name in _V3_BUILD_INPUTS:
        rel = f"formal/{name}"
        path = _v3_inside_root(root, rel, "CLOSURE_FILE_MISSING")
        inputs[rel] = hashlib.sha256(_v3_read_bytes(path, rel, "CLOSURE_FILE_MISSING")).hexdigest()

    seen: set[str] = set()
    todo = [module_name]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        missing_code = "SOURCE_FILE_MISSING" if name == module_name else "CLOSURE_FILE_MISSING"
        rel = _v3_module_to_rel_path(name) if isinstance(name, str) else None
        if rel is None:
            # The module itself is a caller's malformed name; an import the reader found that
            # maps to no file here means the closure cannot be bound at all.
            if name == module_name:
                raise _V3ClosureError(
                    "INVALID_MODULE_NAME",
                    f"Module {name!r} does not map cleanly under formal/Dao/.",
                )
            raise _V3ClosureError(
                "INVALID_CLOSURE_MODULE_NAME",
                f"Imported module {name!r} in the closure of {module_name} does not map "
                "cleanly under formal/Dao/, so the closure cannot be bound.",
            )
        path = _v3_inside_root(root, rel, missing_code)
        data = _v3_read_bytes(path, rel, missing_code)
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise _V3ClosureError(missing_code, f"{rel} is not UTF-8 ({exc}).") from None
        inputs[rel] = hashlib.sha256(data).hexdigest()
        todo.extend(dao_imports(text))

    closure = sorted(seen)
    digest_text = json.dumps(inputs, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return closure, hashlib.sha256(digest_text.encode("utf-8")).hexdigest()


def _v3_is_import_only_barrel(src_path: Path) -> bool:
    """Whether the file is only a header of Dao imports (raises on read or loader errors)."""
    from formal.scripts.lean_source import reexports, scrub_lean_comments_and_strings

    text = src_path.read_text(encoding="utf-8")
    return bool(reexports(scrub_lean_comments_and_strings(text)))


def _v3_fail_closed(
    base: dict[str, Any], reason_code: str, detail: str, *, tampered: bool = False
) -> dict[str, Any]:
    base["verdict"] = "BEI"
    base["exit_code"] = 1
    base["blocks_action"] = True
    base["tampered"] = tampered
    base["reason_code"] = reason_code
    base["reasons"] = [reason_code]
    base["detail"] = detail
    return base


def _v3_not_clean(base: dict[str, Any], reason_code: str, detail: str) -> dict[str, Any]:
    base["reason_code"] = reason_code
    base["reasons"] = [reason_code]
    base["detail"] = detail
    return base


def _v3_resolve_and_hash_source(
    base: dict[str, Any], entry: Mapping[str, Any], root: Path, module_name: str
) -> tuple[Path, str] | dict[str, Any]:
    """(source path, rel path) when the module's own file is inside `root` and matches the
    receipt's `source_sha256`; otherwise the fail-closed result. Shared by every entry kind."""
    rel_path = _v3_module_to_rel_path(module_name)
    if rel_path is None:
        return _v3_not_clean(
            base,
            "INVALID_MODULE_NAME",
            f"Module {module_name!r} does not map cleanly under formal/Dao/.",
        )
    base["source_path"] = rel_path
    try:
        src_path = _v3_inside_root(root, rel_path, "SOURCE_FILE_MISSING")
        actual_src_sha = hashlib.sha256(
            _v3_read_bytes(src_path, rel_path, "SOURCE_FILE_MISSING")
        ).hexdigest()
    except _V3ClosureError as exc:
        return _v3_fail_closed(base, exc.reason_code, f"Module source: {exc.detail}")
    if actual_src_sha != entry["source_sha256"]:
        return _v3_fail_closed(
            base,
            "SOURCE_SHA256_MISMATCH",
            f"On-disk {rel_path} SHA-256 ({actual_src_sha}) != receipt "
            f"source_sha256 ({entry['source_sha256']}).",
            tampered=True,
        )
    return src_path, rel_path


def _v3_check_closure(
    base: dict[str, Any], entry: Mapping[str, Any], root: Path, module_name: str
) -> dict[str, Any] | None:
    """Fail-closed result when closure_sha256 / closure_modules disagree with disk, else None."""
    try:
        closure, actual_closure_sha = _v3_compute_closure(root, module_name)
    except _V3ClosureError as exc:
        return _v3_fail_closed(base, exc.reason_code, exc.detail)
    if actual_closure_sha != entry["closure_sha256"]:
        return _v3_fail_closed(
            base,
            "CLOSURE_SHA256_MISMATCH",
            f"On-disk import closure of {module_name} ({len(closure)} module(s) plus Lean/Lake "
            f"setup) SHA-256 ({actual_closure_sha}) != receipt closure_sha256 "
            f"({entry['closure_sha256']}).",
            tampered=True,
        )
    if "closure_modules" in entry:
        cm = entry["closure_modules"]
        if not (isinstance(cm, int) and not isinstance(cm, bool) and cm == len(closure)):
            return _v3_fail_closed(
                base,
                "CLOSURE_MODULES_MISMATCH",
                f"Receipt closure_modules ({cm!r}) != on-disk closure size ({len(closure)}).",
            )
    return None


def _v3_barrel_state(base: dict[str, Any], src_path: Path, rel_path: str) -> bool | dict[str, Any]:
    """Whether the on-disk file is a pure re-export barrel, or the fail-closed result."""
    try:
        return _v3_is_import_only_barrel(src_path)
    except ImportError as exc:
        return _v3_fail_closed(
            base, "CLOSURE_READER_UNAVAILABLE", f"Cannot load formal.scripts.lean_source ({exc})."
        )
    except (OSError, RuntimeError, UnicodeDecodeError) as exc:
        return _v3_fail_closed(base, "SOURCE_FILE_MISSING", f"Cannot read {rel_path} ({exc}).")


def _v3_axioms_problem(
    base: dict[str, Any], axioms_val: Sequence[str], require_zero_axioms: bool
) -> dict[str, Any] | None:
    """Strictly zero axioms under `require_zero_axioms`; otherwise only the three standard Lean
    axioms. `sorryAx` or any other axiom fails closed either way."""
    permitted: frozenset[str] = frozenset() if require_zero_axioms else STANDARD_LEAN_AXIOMS
    extra = sorted(set(axioms_val) - permitted)
    if not extra:
        return None
    base["proof_standing"] = "DIGEST_CONSISTENT"
    base["evidence"] = "caller_declared"
    policy = "require_zero_axioms=True" if require_zero_axioms else "the standard Lean axioms"
    return _v3_fail_closed(
        base,
        "UNPERMITTED_OBSERVED_AXIOM",
        f"Observed axiom(s) {extra!r} not permitted under {policy}.",
    )


def _v3_checked_declarations_kind(checked_decls: Any) -> str | None:
    """'list' or 'int' when well formed (list of non-empty strings, or non-negative int)."""
    if isinstance(checked_decls, list) and all(isinstance(x, str) and x.strip() for x in checked_decls):
        return "list"
    if isinstance(checked_decls, int) and not isinstance(checked_decls, bool) and checked_decls >= 0:
        return "int"
    return None


def _validate_single_nanoda_v3_entry(
    entry: Mapping[str, Any],
    root: Path,
    *,
    receipt_schema: str,
    require_zero_axioms: bool = True,
    require_schema_key: bool = False,
) -> dict[str, Any]:
    base: dict[str, Any] = {
        "receipt_schema": receipt_schema,
        "module": None,
        "verdict": "WEI",
        "exit_code": 2,
        "blocks_action": False,
        "tampered": False,
        "proof_standing": "SUPPLIED_UNVERIFIED",
        "evidence": "unverified",
        "reason_code": "INVALID_RECEIPT_SCHEMA",
        "reasons": [],
        "source_path": None,
        "observed_axioms": [],
        "detail": "",
        "firewall": "验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS",
    }

    if not isinstance(entry, Mapping):
        base["detail"] = "Receipt entry must be a JSON object."
        base["reasons"] = ["INVALID_RECEIPT_SCHEMA"]
        return base

    try:
        has_float = _v3_contains_float(dict(entry))
    except (UnicodeEncodeError, RecursionError, ValueError, TypeError) as exc:
        return _v3_not_clean(
            base,
            "INVALID_RECEIPT_SCHEMA",
            f"Receipt entry is malformed or exceeds nesting limits ({type(exc).__name__}).",
        )
    if has_float:
        return _v3_not_clean(
            base, "FLOAT_REJECTED", "Receipt contains disallowed floating-point values."
        )

    is_import_only_status = _v3_is_import_only_status(entry.get("status"))
    required = _V3_IMPORT_ONLY_REQUIRED_KEYS if is_import_only_status else _V3_REQUIRED_ENTRY_KEYS
    req_keys = ("schema",) + required if require_schema_key else required
    missing = [k for k in req_keys if k not in entry]
    if missing:
        return _v3_not_clean(
            base,
            "MISSING_REQUIRED_RECEIPT_FIELDS",
            f"Missing required v3 receipt field(s): {', '.join(missing)}.",
        )

    if require_schema_key and entry.get("schema") != NANODA_V3_MODULE_SCHEMA:
        base["detail"] = (
            f"Expected schema {NANODA_V3_MODULE_SCHEMA!r}, got {entry.get('schema')!r}."
        )
        base["reasons"] = ["INVALID_RECEIPT_SCHEMA"]
        return base

    module_name = entry["module"]
    if not _v3_is_nonempty_str(module_name):
        return _v3_not_clean(base, "INVALID_MODULE_NAME", "module must be a non-empty string.")
    base["module"] = module_name

    if is_import_only_status:
        return _validate_import_only_v3_entry(
            base, entry, root, module_name, require_zero_axioms=require_zero_axioms
        )

    for hex_key in ("source_sha256", "closure_sha256", "export_sha256"):
        if not _v3_is_sha256_hex(entry[hex_key]):
            return _v3_not_clean(
                base,
                "INVALID_RECEIPT_DIGEST",
                f"{hex_key} must be a 64-char lowercase hex SHA-256.",
            )

    status_val = entry["status"]
    if not _v3_is_nonempty_str(status_val):
        return _v3_not_clean(base, "INVALID_RECEIPT_STATUS", "status must be a non-empty string.")
    status_norm = status_val.strip().upper()

    checked_decls = entry["checked_declarations"]
    kind = _v3_checked_declarations_kind(checked_decls)
    if kind is None:
        return _v3_not_clean(
            base,
            "INVALID_CHECKED_DECLARATIONS",
            "checked_declarations must be a list of strings or a non-negative integer.",
        )

    is_empty_checked = (kind == "list" and len(checked_decls) == 0) or (
        kind == "int" and checked_decls == 0
    )
    if is_empty_checked and status_norm in _V3_SUCCESS_STATUSES:
        return _v3_fail_closed(
            base,
            "EMPTY_CHECKED_DECLARATIONS",
            f"Receipt status {status_val!r} requires non-empty checked_declarations.",
        )

    axioms_val = entry["axioms"]
    if not isinstance(axioms_val, list) or not all(
        isinstance(a, str) and a.strip() for a in axioms_val
    ):
        return _v3_not_clean(
            base, "INVALID_AXIOMS_FIELD", "axioms must be a list of non-empty strings."
        )
    base["observed_axioms"] = list(axioms_val)

    resolved = _v3_resolve_and_hash_source(base, entry, root, module_name)
    if isinstance(resolved, dict):
        return resolved
    src_path, rel_path = resolved

    closure_fail = _v3_check_closure(base, entry, root, module_name)
    if closure_fail is not None:
        return closure_fail

    axiom_fail = _v3_axioms_problem(base, axioms_val, require_zero_axioms)
    if axiom_fail is not None:
        return axiom_fail

    if status_norm not in _V3_SUCCESS_STATUSES:
        base["proof_standing"] = "DIGEST_CONSISTENT"
        base["evidence"] = "caller_declared"
        return _v3_fail_closed(
            base,
            "RECEIPT_STATUS_NOT_PASS",
            f"Receipt status is {status_val!r}, not PASS/OK/VERIFIED.",
        )

    # The reverse of IMPORT_ONLY_NOT_BARREL: a pure re-export file has no proof object for a
    # checker to have read, so a checked status on it is a false claim.
    barrel = _v3_barrel_state(base, src_path, rel_path)
    if isinstance(barrel, dict):
        return barrel
    if barrel:
        return _v3_fail_closed(
            base,
            "BARREL_CLAIMED_VERIFIED",
            f"Receipt status {status_val!r}, but on-disk {rel_path} is a pure Dao re-export "
            "barrel with no declarations of its own; only IMPORT_ONLY describes it.",
            tampered=True,
        )

    base["verdict"] = "WEI"
    base["exit_code"] = 2
    base["blocks_action"] = False
    base["proof_standing"] = "DIGEST_CONSISTENT"
    base["evidence"] = "caller_declared"
    base["reason_code"] = "CALLER_DECLARED_DIGEST_CONSISTENT"
    base["reasons"] = ["CALLER_DECLARED_DIGEST_CONSISTENT", "NOT_LIVE_INDEPENDENTLY_RECHECKED"]
    base["entry_status"] = status_norm
    base["detail"] = (
        f"Unsigned v3 receipt for {module_name} matches on-disk source_sha256 and "
        f"closure_sha256 and reports axioms={list(axioms_val)!r}; export_sha256 is not "
        "rechecked; capped at DIGEST_CONSISTENT / caller_declared (never "
        "LIVE_INDEPENDENTLY_RECHECKED or DING)."
    )
    return base


def _validate_import_only_v3_entry(
    base: dict[str, Any],
    entry: Mapping[str, Any],
    root: Path,
    module_name: str,
    *,
    require_zero_axioms: bool,
) -> dict[str, Any]:
    """An `IMPORT_ONLY` entry vouches only that `module_name` is, on disk, a pure re-export barrel
    whose source and import closure match the receipt. No proof object was checked for it, so no
    export, declaration count or axiom list is required; optional ones must still be well formed,
    and a non-empty declaration count contradicts the status.
    """
    hex_keys = ("source_sha256", "closure_sha256") + (
        ("export_sha256",) if "export_sha256" in entry else ()
    )
    for hex_key in hex_keys:
        if not _v3_is_sha256_hex(entry[hex_key]):
            return _v3_not_clean(
                base,
                "INVALID_RECEIPT_DIGEST",
                f"{hex_key} must be a 64-char lowercase hex SHA-256.",
            )

    if "checked_declarations" in entry:
        checked_decls = entry["checked_declarations"]
        kind = _v3_checked_declarations_kind(checked_decls)
        if kind is None:
            return _v3_not_clean(
                base,
                "INVALID_CHECKED_DECLARATIONS",
                "checked_declarations must be a list of strings or a non-negative integer.",
            )
        if (kind == "list" and len(checked_decls) > 0) or (kind == "int" and checked_decls > 0):
            return _v3_fail_closed(
                base,
                "IMPORT_ONLY_HAS_CHECKED_DECLARATIONS",
                f"IMPORT_ONLY receipt for {module_name} reports checked_declarations="
                f"{checked_decls!r}; a barrel has no proof object to check.",
                tampered=True,
            )

    axioms_val: list[str] = []
    if "axioms" in entry:
        raw_axioms = entry["axioms"]
        if not isinstance(raw_axioms, list) or not all(
            isinstance(a, str) and a.strip() for a in raw_axioms
        ):
            return _v3_not_clean(
                base, "INVALID_AXIOMS_FIELD", "axioms must be a list of non-empty strings."
            )
        axioms_val = list(raw_axioms)
    base["observed_axioms"] = list(axioms_val)

    resolved = _v3_resolve_and_hash_source(base, entry, root, module_name)
    if isinstance(resolved, dict):
        return resolved
    src_path, rel_path = resolved

    closure_fail = _v3_check_closure(base, entry, root, module_name)
    if closure_fail is not None:
        return closure_fail

    axiom_fail = _v3_axioms_problem(base, axioms_val, require_zero_axioms)
    if axiom_fail is not None:
        return axiom_fail

    barrel = _v3_barrel_state(base, src_path, rel_path)
    if isinstance(barrel, dict):
        return barrel
    if not barrel:
        return _v3_fail_closed(
            base,
            "IMPORT_ONLY_NOT_BARREL",
            f"Receipt status IMPORT_ONLY, but on-disk {rel_path} is not a pure Dao re-export "
            "barrel; a module with its own declarations needs a checked receipt.",
            tampered=True,
        )

    base["verdict"] = "WEI"
    base["exit_code"] = 2
    base["blocks_action"] = False
    base["tampered"] = False
    base["proof_standing"] = "DIGEST_CONSISTENT"
    base["evidence"] = "caller_declared"
    base["reason_code"] = "CALLER_DECLARED_DIGEST_CONSISTENT"
    base["reasons"] = [
        "CALLER_DECLARED_DIGEST_CONSISTENT",
        "NOT_LIVE_INDEPENDENTLY_RECHECKED",
        "IMPORT_ONLY_BARREL",
    ]
    base["entry_status"] = "IMPORT_ONLY"
    base["detail"] = (
        f"Unsigned v3 IMPORT_ONLY receipt for {module_name}: on-disk source and import closure "
        "match, and the file is a pure re-export barrel (no proof object of its own); covers "
        "the module itself only, never its children; capped at DIGEST_CONSISTENT / "
        "caller_declared (never LIVE_INDEPENDENTLY_RECHECKED or DING)."
    )
    return base


def _v3_deeper_module_on_disk(root: Path, mod: str, tgt: str) -> str | None:
    """The first module strictly between `mod` and `tgt` (or `tgt` itself) that has its own
    `formal/....lean` entry: a receipt for `mod` never covers a separate child module.
    Only a missing path is absent; any other filesystem error (a symlink loop included, which
    `Path.is_file()` would hide) counts as present, so coverage fails closed."""
    mod_len = len(mod.split("."))
    parts = tgt.split(".")
    for end in range(mod_len + 1, len(parts) + 1):
        candidate = ".".join(parts[:end])
        rel = _v3_module_to_rel_path(candidate)
        if rel is None:
            continue
        try:
            (root / rel).stat()
        except (FileNotFoundError, NotADirectoryError):
            continue
        except (OSError, RuntimeError):
            return candidate
        return candidate
    return None


def _v3_target_problem(res: dict[str, Any], root: Path, tgt: str) -> dict[str, Any] | None:
    """Fail-closed result when a clean entry result does not cover `tgt`, else None."""
    mod = res.get("module")
    if not isinstance(mod, str) or tgt == mod:
        return None
    if res.get("entry_status") == "IMPORT_ONLY":
        why = "an IMPORT_ONLY barrel covers itself only"
    elif not tgt.startswith(mod + "."):
        why = "the target is outside the module"
    else:
        deeper = _v3_deeper_module_on_disk(root, mod, tgt)
        if deeper is None:
            return None
        why = f"{deeper} is a separate module with its own source file"
    return _v3_fail_closed(
        res, "TARGET_MODULE_MISMATCH", f"Receipt module {mod!r} does not cover target {tgt!r}: {why}."
    )


def validate_nanoda_v3_receipt(
    receipt: Mapping[str, Any] | dict[str, Any],
    repo_root: str | Path | None = None,
    *,
    expected_target: str | None = None,
    require_zero_axioms: bool = True,
) -> dict[str, Any]:
    """Validate an unsigned nanoda v3 receipt — BOTH singular and plural bundle schemas.

    Accepts:
    - Singular per-module schema: `open-mirror-nanoda-module-receipt/v3`
    - Plural bundle schema: `open-mirror-nanoda-module-receipts/v3` (where module entries
      in `modules` carry no per-entry `schema` key, matching
      `empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json`).

    Checks `source_sha256`, `closure_sha256` (and `closure_modules` when present) against disk,
    that `IMPORT_ONLY` entries are barrels and checked entries are not, and the axiom policy.
    `export_sha256` is format-checked only: nanoda is not re-run. Never mints
    `LIVE_INDEPENDENTLY_RECHECKED` or `DING` from an unsigned caller-supplied receipt; clean
    receipts are strictly capped at `DIGEST_CONSISTENT` / `caller_declared` / `WEI`.
    """
    root_error: str | None = None
    try:
        root = (
            Path(repo_root).resolve()
            if repo_root is not None
            else REPO_ROOT
        )
    except (OSError, RuntimeError) as exc:
        root = Path(repo_root) if repo_root is not None else REPO_ROOT
        root_error = f"{type(exc).__name__}: {exc}"
    base: dict[str, Any] = {
        "receipt_schema": None,
        "module": None,
        "verdict": "WEI",
        "exit_code": 2,
        "blocks_action": False,
        "tampered": False,
        "proof_standing": "SUPPLIED_UNVERIFIED",
        "evidence": "unverified",
        "reason_code": "INVALID_RECEIPT_SCHEMA",
        "reasons": ["INVALID_RECEIPT_SCHEMA"],
        "source_path": None,
        "observed_axioms": [],
        "detail": "",
        "firewall": "验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS",
    }

    if not isinstance(receipt, Mapping):
        base["detail"] = "Receipt must be a JSON object."
        return base

    try:
        has_float = _v3_contains_float(dict(receipt))
    except (UnicodeEncodeError, RecursionError, ValueError, TypeError) as exc:
        return _v3_not_clean(
            base,
            "INVALID_RECEIPT_SCHEMA",
            f"Receipt is malformed or exceeds nesting limits ({type(exc).__name__}).",
        )
    if has_float:
        return _v3_not_clean(
            base, "FLOAT_REJECTED", "Receipt contains disallowed floating-point values."
        )
    try:
        receipt = _v3_normalize_json_value(receipt)
    except (UnicodeEncodeError, RecursionError, ValueError, TypeError) as exc:
        if isinstance(exc, ValueError) and str(exc) == "FLOAT_REJECTED":
            return _v3_not_clean(
                base, "FLOAT_REJECTED", "Receipt contains disallowed floating-point values."
            )
        return _v3_not_clean(
            base,
            "INVALID_RECEIPT_SCHEMA",
            f"Receipt contains malformed, cyclic, non-UTF-8, or unsupported values ({type(exc).__name__}).",
        )

    if root_error is not None:
        base["receipt_schema"] = receipt.get("schema")
        return _v3_fail_closed(
            base,
            "CLOSURE_FILE_MISSING",
            f"Cannot resolve repo_root {str(root)!r} ({root_error}); no file the receipt binds "
            "can be read.",
        )

    schema_val = receipt.get("schema")
    base["receipt_schema"] = schema_val
    tgt = expected_target.strip() if isinstance(expected_target, str) else ""

    if schema_val == NANODA_V3_MODULE_SCHEMA:
        res = _validate_single_nanoda_v3_entry(
            receipt,
            root,
            receipt_schema=NANODA_V3_MODULE_SCHEMA,
            require_zero_axioms=require_zero_axioms,
            require_schema_key=True,
        )
        if res["reason_code"] == "CALLER_DECLARED_DIGEST_CONSISTENT" and tgt:
            target_fail = _v3_target_problem(res, root, tgt)
            if target_fail is not None:
                return target_fail
        return res

    if schema_val == NANODA_V3_BUNDLE_SCHEMA:
        if "digest_sha256" not in receipt:
            return _v3_fail_closed(
                base,
                "MISSING_BUNDLE_DIGEST",
                "Plural v3 bundle requires a canonical 'digest_sha256' field.",
            )
        declared_digest = receipt.get("digest_sha256")
        try:
            expected_digest = _v3_canonical_digest(receipt)
        except (UnicodeEncodeError, RecursionError, ValueError, TypeError) as exc:
            return _v3_not_clean(
                base,
                "INVALID_RECEIPT_SCHEMA",
                f"Cannot compute canonical bundle digest ({type(exc).__name__}).",
            )
        if not _v3_is_sha256_hex(declared_digest) or declared_digest != expected_digest:
            return _v3_fail_closed(
                base,
                "BUNDLE_DIGEST_TAMPERED",
                f"Bundle digest_sha256 ({declared_digest!r}) != recomputed "
                f"canonical digest ({expected_digest}).",
                tampered=True,
            )

        modules = receipt.get("modules")
        if not isinstance(modules, list) or not modules:
            return _v3_not_clean(
                base,
                "EMPTY_OR_INVALID_MODULES_LIST",
                "Plural v3 bundle must contain a non-empty 'modules' list.",
            )

        seen_modules: set[str] = set()
        duplicates: list[str] = []
        for item in modules:
            mod = item.get("module") if isinstance(item, Mapping) else None
            if isinstance(mod, str):
                if mod in seen_modules and mod not in duplicates:
                    duplicates.append(mod)
                seen_modules.add(mod)
        if duplicates:
            base["bundle_module_count"] = len(modules)
            return _v3_fail_closed(
                base,
                "DUPLICATE_MODULE_IN_BUNDLE",
                f"Plural v3 bundle lists module(s) {duplicates!r} more than once; which entry "
                "speaks for the module is ambiguous.",
                tampered=True,
            )

        if tgt:
            matched_entry: Mapping[str, Any] | None = None
            matched_len = -1
            for item in modules:
                if not isinstance(item, Mapping):
                    continue
                mod = item.get("module")
                if not isinstance(mod, str):
                    continue
                # An IMPORT_ONLY barrel never covers a child module or declaration by prefix.
                item_import_only = _v3_is_import_only_status(item.get("status"))
                covers = tgt == mod or (not item_import_only and tgt.startswith(mod + "."))
                if covers and len(mod) > matched_len:
                    matched_entry = item
                    matched_len = len(mod)
            if matched_entry is None:
                return _v3_not_clean(
                    base,
                    "MODULE_NOT_IN_RECEIPT_BUNDLE",
                    f"Target {tgt!r} is not covered by any module entry in v3 bundle.",
                )
            res = _validate_single_nanoda_v3_entry(
                matched_entry,
                root,
                receipt_schema=NANODA_V3_BUNDLE_SCHEMA,
                require_zero_axioms=require_zero_axioms,
                require_schema_key=False,
            )
            if res["reason_code"] == "CALLER_DECLARED_DIGEST_CONSISTENT":
                target_fail = _v3_target_problem(res, root, tgt)
                if target_fail is not None:
                    res = target_fail
            res["bundle_module_count"] = len(modules)
            return res

        validated_modules: list[str] = []
        import_only_modules: list[str] = []
        observed_axioms: list[str] = []
        first_non_clean: dict[str, Any] | None = None
        for item in modules:
            res = _validate_single_nanoda_v3_entry(
                item if isinstance(item, Mapping) else {},
                root,
                receipt_schema=NANODA_V3_BUNDLE_SCHEMA,
                require_zero_axioms=require_zero_axioms,
                require_schema_key=False,
            )
            if res["verdict"] == "BEI":
                res["bundle_module_count"] = len(modules)
                return res
            if res["reason_code"] != "CALLER_DECLARED_DIGEST_CONSISTENT":
                if first_non_clean is None:
                    first_non_clean = res
            else:
                if isinstance(res.get("module"), str):
                    if res.get("entry_status") == "IMPORT_ONLY":
                        import_only_modules.append(res["module"])
                    else:
                        validated_modules.append(res["module"])
                observed_axioms.extend(res.get("observed_axioms") or ())

        if first_non_clean is not None:
            first_non_clean["bundle_module_count"] = len(modules)
            return first_non_clean

        if not validated_modules:
            out = _v3_not_clean(
                base,
                "NO_VERIFIED_MODULES_IN_BUNDLE",
                f"Unsigned v3 bundle holds only {len(import_only_modules)} IMPORT_ONLY barrel "
                "module(s) and no checked module; a barrel has no proof object, so the bundle "
                "vouches for no proof.",
            )
            out["receipt_schema"] = NANODA_V3_BUNDLE_SCHEMA
            out["validated_modules"] = []
            out["import_only_modules"] = import_only_modules
            out["bundle_module_count"] = len(modules)
            return out

        clean_modules = validated_modules + import_only_modules
        bundle_reasons = ["CALLER_DECLARED_DIGEST_CONSISTENT", "NOT_LIVE_INDEPENDENTLY_RECHECKED"]
        if import_only_modules:
            bundle_reasons.append("IMPORT_ONLY_BARREL")
        return {
            "receipt_schema": NANODA_V3_BUNDLE_SCHEMA,
            "module": clean_modules[0] if len(clean_modules) == 1 else None,
            "validated_modules": validated_modules,
            "import_only_modules": import_only_modules,
            "bundle_module_count": len(modules),
            "verdict": "WEI",
            "exit_code": 2,
            "blocks_action": False,
            "tampered": False,
            "proof_standing": "DIGEST_CONSISTENT",
            "evidence": "caller_declared",
            "reason_code": "CALLER_DECLARED_DIGEST_CONSISTENT",
            "reasons": bundle_reasons,
            "source_path": None,
            "observed_axioms": sorted(set(observed_axioms)),
            "detail": (
                f"Unsigned v3 bundle validated {len(validated_modules)} checked and "
                f"{len(import_only_modules)} IMPORT_ONLY barrel module(s) of {len(modules)} "
                "against on-disk source_sha256, closure_sha256 and axioms; export_sha256 is not "
                "rechecked; capped at DIGEST_CONSISTENT / caller_declared (never "
                "LIVE_INDEPENDENTLY_RECHECKED or DING)."
            ),
            "firewall": "验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS",
        }

    base["detail"] = (
        f"Expected schema {NANODA_V3_MODULE_SCHEMA!r} or {NANODA_V3_BUNDLE_SCHEMA!r}, "
        f"got {schema_val!r}."
    )
    return base
