"""Second-checker execution, receipt verification, and claim auditing."""

from __future__ import annotations

from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any, Sequence

from mirror.cards import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    ClaimAuditResult,
    OmissionItem,
    _short_phrase,
)
from ._tools import *  # noqa: F401,F403
from ._tools import (
    _lean_code_lines,
    _lean_declaration_start,
    _lean_header_end,
    _DECL_HEADER_RE,
    _DETERMINISTIC_REPLAY_EVIDENCE_RE,
    _DUAL_KERNEL_HINT_KINDS,
    _FORMAL_LEAN_THEOREM_CLAIM_RE,
    _HARD_TAMPER_OR_REFUTE_CODES,
    _LEAN_BLOCK_TOKEN_RE,
    _LEAN_BUILD_EVIDENCE_RE,
    _LEAN_HEADER_TOKEN_RE,
    _LEAN_MASK_TOKEN_RE,
    _LEAN_NAME,
    _LEAN_SCOPE_RE,
    _MODULE_NAME_RE,
    _NANODA_SKIPPED_RE,
    _NANODA_SUCCESS_RE,
    _NON_THEOREM_LEAN_REF_RE,
    _NON_THEOREM_REPLAY_HINT_KINDS,
    _NON_THEOREM_WASM_REF_RE,
    _PLACEHOLDER_REVIEWERS,
    _PLACEHOLDER_REVIEW_MEDIUMS,
    _SHA256_HEX_RE,
    _SINGLE_KERNEL_HINT_KINDS,
    _WALL_BIT_NAMES,
    _canonical_receipt_payload,
    _check_current_build,
    _current_tree_inputs,
    _is_executable_file,
    _is_sha256_hex,
    _is_strict_int,
    _list_module_declarations,
    _module_source_rel,
    _probe_nanoda_version,
    _resolve_formal_dir,
    _resolve_repo_root,
    _validate_permitted_axioms,
)


def run_second_checker(
    module_name: str,
    declarations: Sequence[str] | None = None,
    *,
    repo_root: Path | None = None,
    formal_dir: str | Path | None = None,
    nanoda_bin: str | Path | None = None,
    lean4export_bin: str | Path | None = None,
    permitted_axioms: Sequence[str] = (),
    num_threads: int = 4,
    stack_size_bytes: int = 67108864,
    timeout_s: int = 180,
    require_current_tree: bool = False,
    save_export: Path | None = None,
) -> dict[str, Any]:
    """Run lean4export + nanoda. Current-tree mode needs named zero-axiom Dao
    targets and a prior local Lake build. It refuses mismatches with ValueError.
    Pass a new save_export path to retain the checked proof stream for replay.
    """
    mod = str(module_name).strip()
    if not mod or not _MODULE_NAME_RE.fullmatch(mod):
        raise ValueError(f"Invalid Lean module name: {module_name!r}")
    if not _is_strict_int(num_threads) or num_threads <= 0:
        raise ValueError("num_threads must be a positive int")
    if not _is_strict_int(stack_size_bytes) or stack_size_bytes <= 0:
        raise ValueError("stack_size_bytes must be a positive int")
    if not _is_strict_int(timeout_s) or timeout_s <= 0:
        raise ValueError("timeout_s must be a positive int")

    permitted = _validate_permitted_axioms(permitted_axioms)
    root = _resolve_repo_root(repo_root)
    source_rel = _module_source_rel(mod)
    source_file = root / source_rel
    if not source_file.is_file():
        raise FileNotFoundError(f"Lean source file not found: {source_file}")
    source_sha = sha256_file(source_file)

    if require_current_tree:
        if (permitted or not declarations or isinstance(declarations, str)
                or any(not isinstance(d, str) or not d.strip() for d in declarations)):
            raise ValueError("Current-tree checks require explicit declarations and no permitted axioms")
        if formal_dir is not None and Path(formal_dir).resolve() != root / "formal":
            raise ValueError("Current-tree checks cannot use another formal_dir")
        formal_dir = root / "formal"  # Disable the automatic main-worktree fallback.

    tools = find_second_checker_tools(
        root,
        nanoda_bin=nanoda_bin,
        lean4export_bin=lean4export_bin,
        formal_dir=formal_dir,
    )
    if not tools.available or tools.nanoda_bin is None or tools.lean4export_bin is None or tools.lake_bin is None or tools.formal_dir is None:
        return {
            "schema": SECOND_CHECKER_RECEIPT_SCHEMA,
            "checker": "nanoda_bin",
            "checker_version": "unavailable",
            "exporter": "lean4export",
            "exporter_version": "unavailable",
            "format_version": "",
            "lean_version": "",
            "target": mod,
            "source_path": source_rel,
            "source_sha256": source_sha,
            "export_sha256": "",
            "declarations": list(declarations) if declarations else [],
            "checked_declarations_count": 0,
            "permitted_axioms": list(permitted),
            "axioms_observed": [],
            "sorry_count": 0,
            "returncode": -1,
            "stdout_summary": "",
            "stderr_summary": tools.reason,
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "receipt_digest_sha256": "",
        }

    # Verify source parity if formal_dir lives in another checkout (e.g. main worktree).
    formal_source = tools.formal_dir.parent / source_rel
    if not formal_source.is_file() or sha256_file(formal_source) != source_sha:
        return {
            "schema": SECOND_CHECKER_RECEIPT_SCHEMA,
            "checker": "nanoda_bin",
            "checker_version": getattr(
                sys.modules.get("mirror.verifiers.second_checker"),
                "_probe_nanoda_version",
                _probe_nanoda_version,
            )(tools.nanoda_bin),
            "exporter": "lean4export",
            "exporter_version": "",
            "format_version": "",
            "lean_version": "",
            "target": mod,
            "source_path": source_rel,
            "source_sha256": source_sha,
            "export_sha256": "",
            "declarations": list(declarations) if declarations else [],
            "checked_declarations_count": 0,
            "permitted_axioms": list(permitted),
            "axioms_observed": [],
            "sorry_count": 0,
            "returncode": -1,
            "stdout_summary": "",
            "stderr_summary": f"formal_dir source mismatch against {source_rel}",
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "receipt_digest_sha256": "",
        }

    if declarations is not None:
        decl_list = [str(d).strip() for d in declarations if str(d).strip()]
    else:
        decl_list = _list_module_declarations(tools.lake_bin, tools.formal_dir, mod, timeout_s=timeout_s)
    if not decl_list:
        raise ValueError(f"No declarations resolved for module {mod!r}")

    export_env = None
    if require_current_tree:
        inputs = _current_tree_inputs(root, mod, decl_list)
        export_env = _check_current_build(tools.formal_dir, mod, inputs, tools.lake_bin, timeout_s)
        # Source text and an export can both mention an imported declaration.
        # Check actual ownership in the exact environment used for export.
        owned = _list_module_declarations(
            tools.lake_bin, tools.formal_dir, mod, timeout_s=timeout_s, export_env=export_env,
        )
        missing = sorted(set(decl_list).difference(owned))
        if missing:
            raise ValueError(f"Declarations not owned by compiled module {mod}: {missing}")

    with tempfile.TemporaryDirectory(prefix="open_mirror_nanoda_") as tmpdir:
        tmp = Path(tmpdir)
        ndjson_path = tmp / "export.ndjson"
        cfg_path = tmp / "nanoda.json"

        exp_cmd = [str(tools.lean4export_bin), mod, "--", *decl_list]
        if not require_current_tree:
            exp_cmd = [str(tools.lake_bin), "env", *exp_cmd]
        with ndjson_path.open("wb") as out_fh:
            exp_proc = subprocess.run(
                exp_cmd,
                cwd=str(tools.formal_dir),
                env=export_env,
                stdout=out_fh,
                stderr=subprocess.PIPE,
                timeout=timeout_s,
                check=False,
            )
        if exp_proc.returncode != 0:
            err_txt = exp_proc.stderr.decode("utf-8", errors="replace").strip()
            return {
                "schema": SECOND_CHECKER_RECEIPT_SCHEMA,
                "checker": "nanoda_bin",
                "checker_version": getattr(
                sys.modules.get("mirror.verifiers.second_checker"),
                "_probe_nanoda_version",
                _probe_nanoda_version,
            )(tools.nanoda_bin),
                "exporter": "lean4export",
                "exporter_version": "",
                "format_version": "",
                "lean_version": "",
                "target": mod,
                "source_path": source_rel,
                "source_sha256": source_sha,
                "export_sha256": "",
                "declarations": decl_list,
                "checked_declarations_count": 0,
                "permitted_axioms": list(permitted),
                "axioms_observed": [],
                "sorry_count": 0,
                "returncode": exp_proc.returncode,
                "stdout_summary": "",
                "stderr_summary": f"lean4export failed: {err_txt}",
                "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "receipt_digest_sha256": "",
            }

        export_sha = sha256_file(ndjson_path)
        inspected = inspect_ndjson_export(
            ndjson_path, required_declarations=decl_list if require_current_tree else (),
        )
        meta = inspected["meta"]
        exporter_meta = meta.get("exporter") if isinstance(meta.get("exporter"), dict) else {}
        format_meta = meta.get("format") if isinstance(meta.get("format"), dict) else {}
        lean_meta = meta.get("lean") if isinstance(meta.get("lean"), dict) else {}
        if export_env is not None and (
            export_env["ELAN_TOOLCHAIN"] != f"leanprover/lean4:v{lean_meta.get('version')}"
            or not str(format_meta.get("version")).startswith(EXPECTED_EXPORT_FORMAT_MAJOR_MINOR)
        ):
            raise ValueError("Export format or Lean toolchain differs from current-tree requirements")

        cfg_payload = {
            "export_file_path": str(ndjson_path),
            "use_stdin": False,
            "num_threads": num_threads,
            "stack_size_bytes": stack_size_bytes,
            "permitted_axioms": list(permitted),
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": False,
            "print_axioms": False,
            "print_success_message": True,
        }
        cfg_path.write_text(json.dumps(cfg_payload, indent=2), encoding="utf-8")

        nan_proc = subprocess.run(
            [str(tools.nanoda_bin), str(cfg_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        stdout_s = (nan_proc.stdout or "").strip()
        stderr_s = (nan_proc.stderr or "").strip()
        match = _NANODA_SUCCESS_RE.search(stdout_s)
        checked_count = int(match.group(1)) if match else 0
        axioms_obs = list(inspected["axioms_observed"])
        sorry_count = 1 if ("sorryAx" in axioms_obs or inspected["sorry_in_names"]) else 0

        receipt: dict[str, Any] = {
            "schema": SECOND_CHECKER_RECEIPT_SCHEMA,
            "checker": "nanoda_bin",
            "checker_version": getattr(
                sys.modules.get("mirror.verifiers.second_checker"),
                "_probe_nanoda_version",
                _probe_nanoda_version,
            )(tools.nanoda_bin),
            "exporter": str(exporter_meta.get("name") or "lean4export"),
            "exporter_version": str(exporter_meta.get("version") or ""),
            "format_version": str(format_meta.get("version") or ""),
            "lean_version": str(lean_meta.get("version") or ""),
            "target": mod,
            "source_path": source_rel,
            "source_sha256": source_sha,
            "export_sha256": export_sha,
            "declarations": decl_list,
            "checked_declarations_count": checked_count,
            "permitted_axioms": list(permitted),
            "axioms_observed": axioms_obs,
            "sorry_count": sorry_count,
            "returncode": nan_proc.returncode,
            "stdout_summary": stdout_s,
            "stderr_summary": stderr_s,
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        }
        if require_current_tree:
            if inputs != _current_tree_inputs(root, mod, decl_list) or inputs[source_rel] != source_sha:
                raise ValueError("Current-tree inputs changed during export")
            if nan_proc.returncode == 0 and checked_count != inspected["declaration_blocks"]:
                raise ValueError("nanoda checked count differs from exported declaration count")
            receipt["current_tree_inputs"] = inputs
        if save_export is not None and nan_proc.returncode == 0:
            with ndjson_path.open("rb") as stream, save_export.open("xb") as output:
                shutil.copyfileobj(stream, output)
        receipt["receipt_digest_sha256"] = compute_receipt_digest(receipt)
        return receipt


def _target_matches(receipt_target: str, declarations: tuple[str, ...], expected_target: str) -> bool:
    exp = expected_target.strip()
    if not exp or exp == "unspecified":
        return False
    return receipt_target == exp or exp in declarations


def verify_second_checker_receipt(
    receipt: dict[str, Any],
    *,
    repo_root: Path | None = None,
    expected_target: str | None = None,
    expected_source_sha256: str | None = None,
    expected_export_sha256: str | None = None,
    require_zero_axioms: bool = False,
    ndjson_path: Path | None = None,
    require_current_tree: bool = False,
) -> SecondCheckerVerification:
    """Check the receipt. require_current_tree also needs repo_root and the live runner's
    closure binding. Pass ndjson_path to independently re-check the exported declarations.
    """
    if not isinstance(receipt, dict):
        return SecondCheckerVerification(
            valid=False,
            tampered=True,
            stale=False,
            mismatched=True,
            independent=False,
            checker="unknown",
            checker_version="",
            target="",
            source_path="",
            source_sha256="",
            export_sha256="",
            receipt_digest_sha256="",
            declarations=(),
            checked_declarations_count=0,
            axioms_observed=(),
            permitted_axioms=(),
            sorry_count=0,
            error_code="INVALID_RECEIPT_TYPE",
            note="Second-checker receipt must be a JSON object.",
        )

    checker_raw = str(receipt.get("checker") or "").strip()
    checker_norm = checker_raw.lower()
    checker_version = str(receipt.get("checker_version") or "").strip()
    target = str(receipt.get("target") or "").strip()
    source_path = str(receipt.get("source_path") or "").strip()
    source_sha = str(receipt.get("source_sha256") or "").strip()
    export_sha = str(receipt.get("export_sha256") or "").strip()
    rec_digest = str(receipt.get("receipt_digest_sha256") or "").strip()
    stdout_summary = str(receipt.get("stdout_summary") or "").strip()

    raw_decls = receipt.get("declarations")
    declarations = (
        tuple(str(d).strip() for d in raw_decls if isinstance(d, str) and d.strip())
        if isinstance(raw_decls, list)
        else ()
    )
    raw_perm = receipt.get("permitted_axioms")
    permitted = (
        tuple(str(a).strip() for a in raw_perm if isinstance(a, str) and a.strip())
        if isinstance(raw_perm, list)
        else ()
    )
    raw_obs = receipt.get("axioms_observed")
    observed = (
        tuple(str(a).strip() for a in raw_obs if isinstance(a, str) and a.strip())
        if isinstance(raw_obs, list)
        else ()
    )
    checked_count = receipt.get("checked_declarations_count")
    sorry_count = receipt.get("sorry_count")
    returncode = receipt.get("returncode")

    def _fail(
        code: str,
        note: str,
        *,
        tampered: bool = False,
        stale: bool = False,
        mismatched: bool = False,
        independent: bool = False,
    ) -> SecondCheckerVerification:
        return SecondCheckerVerification(
            valid=False,
            tampered=tampered,
            stale=stale,
            mismatched=mismatched,
            independent=independent,
            checker=checker_raw or "none",
            checker_version=checker_version,
            target=target,
            source_path=source_path,
            source_sha256=source_sha,
            export_sha256=export_sha,
            receipt_digest_sha256=rec_digest,
            declarations=declarations,
            checked_declarations_count=checked_count if _is_strict_int(checked_count) else 0,
            axioms_observed=observed,
            permitted_axioms=permitted,
            sorry_count=sorry_count if _is_strict_int(sorry_count) else 0,
            error_code=code,
            note=note,
        )

    if receipt.get("schema") != SECOND_CHECKER_RECEIPT_SCHEMA:
        return _fail("INVALID_SCHEMA", "Unexpected or missing second-checker receipt schema.", mismatched=True)

    if is_non_independent_checker(checker_norm) or not is_independent_lean_checker(checker_norm):
        return _fail(
            "NON_INDEPENDENT_CHECKER",
            f"Checker {checker_raw!r} is not an independent external Lean proof kernel.",
            mismatched=True,
            independent=False,
        )

    if not target or not source_path:
        return _fail("MISSING_TARGET_OR_SOURCE", "Receipt missing target or source_path.", mismatched=True, independent=True)

    if not _is_sha256_hex(source_sha) or not _is_sha256_hex(export_sha) or not _is_sha256_hex(rec_digest):
        return _fail(
            "INVALID_DIGEST_FORMAT",
            "source_sha256, export_sha256, and receipt_digest_sha256 must be 64-char hex SHA-256.",
            tampered=True,
            mismatched=True,
            independent=True,
        )

    if not isinstance(raw_decls, list) or not declarations or len(declarations) != len(raw_decls):
        return _fail("MISSING_DECLARATIONS", "Receipt must bind a non-empty list of checked declarations.", mismatched=True, independent=True)

    if not isinstance(raw_perm, list) or not isinstance(raw_obs, list):
        return _fail("INVALID_AXIOM_LISTS", "permitted_axioms and axioms_observed must be lists.", mismatched=True, independent=True)

    if not _is_strict_int(checked_count) or checked_count <= 0:
        return _fail("INVALID_CHECKED_COUNT", "checked_declarations_count must be a positive int.", mismatched=True, independent=True)

    if not _is_strict_int(sorry_count) or sorry_count != 0:
        return _fail("SORRY_AXIOM_PRESENT", f"Receipt reports non-zero sorry_count={sorry_count!r}.", mismatched=True, independent=True)

    if not _is_strict_int(returncode) or returncode != 0:
        return _fail("CHECKER_FAILED", f"Second checker exited with returncode={returncode!r}.", mismatched=True, independent=True)

    expected_digest = compute_receipt_digest(receipt)
    if rec_digest != expected_digest:
        return _fail(
            "RECEIPT_DIGEST_TAMPERED",
            "Canonical receipt_digest_sha256 mismatch (receipt payload was modified).",
            tampered=True,
            mismatched=True,
            independent=True,
        )

    if _NANODA_SKIPPED_RE.search(stdout_summary):
        return _fail(
            "UNPERMITTED_AXIOMS_SKIPPED",
            "Checker output reports skipped unpermitted axioms.",
            mismatched=True,
            independent=True,
        )

    if checker_norm in ("nanoda_bin", "nanoda"):
        match = _NANODA_SUCCESS_RE.search(stdout_summary)
        if not match or int(match.group(1)) != checked_count:
            return _fail(
                "STDOUT_COUNT_MISMATCH",
                "nanoda_bin stdout summary missing or disagrees with checked_declarations_count.",
                tampered=True,
                mismatched=True,
                independent=True,
            )

    if any(ax in FORBIDDEN_AXIOMS for ax in observed) or any(ax in FORBIDDEN_AXIOMS for ax in permitted):
        return _fail(
            "FORBIDDEN_SORRY_AXIOM",
            "sorryAx is forbidden in permitted_axioms and axioms_observed.",
            mismatched=True,
            independent=True,
        )

    for ax in permitted:
        if ax not in STANDARD_LEAN_AXIOMS:
            return _fail(
                "NON_STANDARD_PERMITTED_AXIOM",
                f"Non-standard axiom {ax!r} in permitted_axioms.",
                mismatched=True,
                independent=True,
            )

    for ax in observed:
        if ax not in STANDARD_LEAN_AXIOMS or ax not in permitted:
            return _fail(
                "UNPERMITTED_OBSERVED_AXIOM",
                f"Observed axiom {ax!r} is not standard and explicitly permitted.",
                mismatched=True,
                independent=True,
            )

    bound = "current_tree_inputs" in receipt
    if (require_current_tree and not bound) or (bound and repo_root is None):
        return _fail("MISSING_CURRENT_TREE", "Need repo_root and a current-tree receipt.",
                     mismatched=True, independent=True)
    if (require_zero_axioms and (observed or permitted)) or (bound and (raw_obs or raw_perm)):
        return _fail(
            "AXIOMS_NOT_EMPTY",
            f"Zero-axiom contract violated: observed={list(observed)}, permitted={list(permitted)}.",
            mismatched=True,
            independent=True,
        )

    # Named checks are a subset. They cannot certify their entire parent module.
    if expected_target is not None and (
        not _target_matches(target, declarations, expected_target)
        or (bound and expected_target.strip() not in declarations)
    ):
        return _fail(
            "TARGET_MISMATCH",
            f"Receipt target {target!r} / declarations do not match expected target {expected_target!r}.",
            mismatched=True,
            independent=True,
        )

    if expected_source_sha256 is not None and source_sha != expected_source_sha256.strip():
        return _fail(
            "EXPECTED_SOURCE_SHA_MISMATCH",
            "Receipt source_sha256 does not match expected_source_sha256.",
            mismatched=True,
            independent=True,
        )

    if expected_export_sha256 is not None and export_sha != expected_export_sha256.strip():
        return _fail(
            "EXPECTED_EXPORT_SHA_MISMATCH",
            "Receipt export_sha256 does not match expected_export_sha256.",
            mismatched=True,
            independent=True,
        )

    if repo_root is not None:
        root = Path(repo_root).resolve()
        if bound:
            try:
                inputs = _current_tree_inputs(root, target, declarations)
                toolchain = (root / "formal/lean-toolchain").read_text(encoding="utf-8").strip()
                if (source_path != _module_source_rel(target) or inputs != receipt["current_tree_inputs"]
                        or toolchain != f"leanprover/lean4:v{receipt.get('lean_version')}"
                        or not str(receipt.get("format_version")).startswith(EXPECTED_EXPORT_FORMAT_MAJOR_MINOR)):
                    raise ValueError("Dao source closure or toolchain inputs differ")
            except (OSError, ValueError) as exc:
                return _fail("CURRENT_TREE_MISMATCH", str(exc), stale=True, independent=True)
        disk_source = root / source_path
        if not disk_source.is_file():
            return _fail(
                "SOURCE_MISSING_ON_DISK",
                f"Source file {source_path!r} does not exist on disk.",
                stale=True,
                independent=True,
            )
        if sha256_file(disk_source) != source_sha:
            return _fail(
                "SOURCE_STALE_ON_DISK",
                f"Source file {source_path!r} on disk changed since receipt generation.",
                stale=True,
                independent=True,
            )

    if ndjson_path is not None:
        if not ndjson_path.is_file():
            return _fail(
                "EXPORT_MISSING_ON_DISK",
                f"NDJSON export file {ndjson_path} does not exist on disk.",
                stale=True,
                independent=True,
            )
        if sha256_file(ndjson_path) != export_sha:
            return _fail(
                "EXPORT_SHA_MISMATCH_ON_DISK",
                f"NDJSON export file {ndjson_path} SHA-256 differs from receipt export_sha256.",
                tampered=True,
                mismatched=True,
                independent=True,
            )
        if bound:
            try:
                inspected = inspect_ndjson_export(ndjson_path, required_declarations=declarations)
                meta = inspected["meta"]
                if (meta["lean"]["version"] != receipt.get("lean_version")
                        or meta["format"]["version"] != receipt.get("format_version")
                        or inspected["declaration_blocks"] != checked_count
                        or inspected["axioms_observed"] or inspected["sorry_in_names"]):
                    raise ValueError("Export metadata, declaration count or axioms differ from receipt")
            except (OSError, ValueError, TypeError, KeyError) as exc:
                return _fail("EXPORT_CONTENT_MISMATCH", str(exc), mismatched=True, independent=True)

    return SecondCheckerVerification(
        valid=True,
        tampered=False,
        stale=False,
        mismatched=False,
        independent=True,
        checker=checker_raw,
        checker_version=checker_version,
        target=target,
        source_path=source_path,
        source_sha256=source_sha,
        export_sha256=export_sha,
        receipt_digest_sha256=rec_digest,
        declarations=declarations,
        checked_declarations_count=checked_count,
        axioms_observed=observed,
        permitted_axioms=permitted,
        sorry_count=0,
        error_code="OK",
        note=f"Verified {checked_count} declarations via independent checker {checker_raw} ({checker_version}).",
    )


def _extract_structured_receipt(
    independent_checker: str | bool | dict[str, Any] | None,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
    explicit_receipt: dict[str, Any] | None,
) -> dict[str, Any] | None:
    if isinstance(explicit_receipt, dict):
        return explicit_receipt
    if isinstance(independent_checker, dict):
        if independent_checker.get("schema") == SECOND_CHECKER_RECEIPT_SCHEMA:
            return independent_checker
        nested = independent_checker.get("receipt")
        if isinstance(nested, dict) and nested.get("schema") == SECOND_CHECKER_RECEIPT_SCHEMA:
            return nested
    if isinstance(evidence, dict):
        if evidence.get("schema") == SECOND_CHECKER_RECEIPT_SCHEMA:
            return evidence
        for key in ("second_checker_receipt", "receipt"):
            cand = evidence.get(key)
            if isinstance(cand, dict) and cand.get("schema") == SECOND_CHECKER_RECEIPT_SCHEMA:
                return cand
    return None


def _sanitize_non_theorem_lean_refs(
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
) -> str | dict[str, Any] | list[str] | tuple[str, ...] | None:
    """Neutralize non-theorem doc anchor phrases ('Lean anchors', 'Lean links') in evidence."""
    if isinstance(evidence, str):
        return _NON_THEOREM_LEAN_REF_RE.sub("doc", evidence)
    if isinstance(evidence, list):
        return [_NON_THEOREM_LEAN_REF_RE.sub("doc", str(x)) if isinstance(x, str) else x for x in evidence]
    if isinstance(evidence, tuple):
        return tuple(_NON_THEOREM_LEAN_REF_RE.sub("doc", str(x)) if isinstance(x, str) else x for x in evidence)
    if isinstance(evidence, dict):
        cleaned: dict[str, Any] = {}
        for k, v in evidence.items():
            cleaned[k] = _NON_THEOREM_LEAN_REF_RE.sub("doc", v) if isinstance(v, str) else v
        return cleaned
    return evidence


def _sanitize_checker_arg(
    independent_checker: str | bool | dict[str, Any] | None,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
) -> tuple[str | bool | dict[str, Any] | None, str | None]:
    """Reject single-kernel/C++-family checkers (`leanchecker`, `lean`, `self`) before audit_ai_claim."""
    raw = independent_checker
    if raw is None and isinstance(evidence, dict):
        raw = evidence.get("independent_checker")
        if raw is None:
            raw = evidence.get("external_checker")
    if isinstance(raw, dict):
        filtered = {
            k: v
            for k, v in raw.items()
            if not is_non_independent_checker(str(k)) and not is_non_independent_checker(str(v))
        }
        if not filtered:
            return "none", "leanchecker" if any("leanchecker" in str(k).lower() for k in raw) else "none"
        return filtered, None
    if isinstance(raw, str) and is_non_independent_checker(raw):
        return "none", raw.strip() or "none"
    return independent_checker, None


def audit_claim_with_second_checker(
    claim: str,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None = None,
    sorry_count: int | None = None,
    line_count: int | None = None,
    independent_checker: str | bool | dict[str, Any] | None = None,
    physical_scope: str | dict[str, Any] | None = None,
    mode: str = "compact",
    *,
    second_checker_receipt: dict[str, Any] | None = None,
    repo_root: Path | None = None,
    expected_target: str | None = None,
    require_zero_axioms: bool = False,
) -> ClaimAuditResult:
    """Audit a formal or empirical claim using verified second-kernel Lean receipts.

    Wraps `mirror_core.audit_ai_claim` without mutating frozen `mirror_core.py`:
    - Verifies `open-mirror-second-checker-receipt/v1` receipts cryptographically (and
      optionally against `repo_root` on-disk source SHA-256 and `expected_target`).
    - Rejects `leanchecker` / `lean4checker` / `lean` / `self` (stays `SINGLE_KERNEL_TRUST_BOUNDARY`).
    - Fails closed (`OBSTRUCTED`) on tampered receipts or `sorryAx` / unpermitted axioms.
    - Neutralizes non-theorem doc-anchor cues (`"Lean anchors"`, `"Lean links"`) in receipts.
    """
    from mirror.legacy.mirror_core import audit_ai_claim  # noqa: PLC0415

    receipt_obj = _extract_structured_receipt(independent_checker, evidence, second_checker_receipt)
    if receipt_obj is None:
        sanitized_checker, rejected_label = _sanitize_checker_arg(independent_checker, evidence)
        sanitized_ev = _sanitize_non_theorem_lean_refs(evidence)
        if isinstance(sanitized_ev, dict) and rejected_label is not None:
            sanitized_ev = dict(sanitized_ev)
            if "independent_checker" in sanitized_ev:
                sanitized_ev["independent_checker"] = "none"
            if "external_checker" in sanitized_ev:
                sanitized_ev["external_checker"] = "none"
        res = audit_ai_claim(
            claim=claim,
            evidence=sanitized_ev,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker=sanitized_checker,
            physical_scope=physical_scope,
            mode=mode,
        )
        if rejected_label and rejected_label != "none":
            return replace(res, independent_checker=rejected_label)
        return res

    ver = verify_second_checker_receipt(
        receipt_obj,
        repo_root=repo_root,
        expected_target=expected_target,
        require_zero_axioms=require_zero_axioms,
    )

    if ver.valid:
        checker_label = f"{ver.checker} ({ver.checker_version})" if ver.checker_version else ver.checker
        verified_ev_line = (
            f"Lean 4 .olean exported ({ver.target}, export_sha256={ver.export_sha256[:12]}) "
            f"and verified by {checker_label}: {ver.checked_declarations_count} declarations, "
            f"0 sorry, axioms={list(ver.axioms_observed)}."
        )
        if isinstance(evidence, dict):
            clean_ev: dict[str, Any] = {
                k: v
                for k, v in evidence.items()
                if k not in ("second_checker_receipt", "receipt", "schema", "axioms")
            }
            clean_ev["lean_check"] = verified_ev_line
            clean_ev["sorry_count"] = 0
        else:
            clean_ev = {"lean_check": verified_ev_line, "sorry_count": 0}
        return audit_ai_claim(
            claim=claim,
            evidence=clean_ev,
            sorry_count=sorry_count if sorry_count is not None else 0,
            line_count=line_count,
            independent_checker=checker_label,
            physical_scope=physical_scope,
            mode=mode,
        )

    if ver.error_code == "NON_INDEPENDENT_CHECKER":
        single_ev = {
            "lean_check": f"Single-kernel check only ({ver.checker}); no independent external replay.",
            "sorry_count": sorry_count if sorry_count is not None else ver.sorry_count,
        }
        res = audit_ai_claim(
            claim=claim,
            evidence=single_ev,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker="none",
            physical_scope=physical_scope,
            mode=mode,
        )
        return replace(res, independent_checker=ver.checker)

    # Receipt invalid, tampered, stale, target-mismatched, or carrying sorryAx / unpermitted axiom.
    sorry_for_audit = 1 if ver.error_code in ("FORBIDDEN_SORRY_AXIOM", "SORRY_AXIOM_PRESENT") else sorry_count
    failed_ev = {
        "lean_check": f"Second-checker verification failed ({ver.error_code}): {ver.note}",
    }
    base_res = audit_ai_claim(
        claim=claim,
        evidence=failed_ev,
        sorry_count=sorry_for_audit,
        line_count=line_count,
        independent_checker="failed",
        physical_scope=physical_scope,
        mode=mode,
    )

    hard_tamper_or_refute = ver.tampered or ver.error_code in _HARD_TAMPER_OR_REFUTE_CODES
    if not hard_tamper_or_refute:
        return replace(base_res, independent_checker=ver.checker)

    extra_claim = ClaimClassification(
        excerpt=_short_phrase(f"{ver.error_code}: {ver.note}", 110),
        status="OBSTRUCTED",
        reason_code="SECOND_CHECKER_RECEIPT_INVALID",
        explanation=f"Second-checker receipt failed verification ({ver.error_code}): {ver.note}",
    )
    extra_omission = OmissionItem(
        category="second_checker_failure",
        title=f"Second-checker receipt rejected ({ver.error_code})",
        detail=ver.note,
        severity="high",
    )
    new_claims = [extra_claim, *base_res.claims]
    new_omissions = [extra_omission, *base_res.omissions]
    new_obs_count = sum(1 for c in new_claims if c.status == "OBSTRUCTED")
    wf = base_res.wen_frame
    new_wf = WenMirrorFrame(
        ding=f"[{base_res.proof_status}] Second-checker receipt rejected ({ver.error_code})",
        jing=wf.jing,
        lue=" / ".join(o.title for o in new_omissions[:3]),
        que=f"[OBSTRUCTED:SECOND_CHECKER_RECEIPT_INVALID] {_short_phrase(extra_claim.excerpt, 58)}",
        tan="Which exact digest, axiom, or target binding failed in the second-checker receipt?",
        shoujie=wf.shoujie,
        surface_inner_alignment=SURFACE_INNER_SPLIT,
    )
    return replace(
        base_res,
        overall_status="OBSTRUCTED",
        independent_checker=ver.checker,
        claims=new_claims,
        omissions=new_omissions,
        obstructed_count=new_obs_count,
        wen_frame=new_wf,
        overall_certification=CERTIFICATION_FIREWALL,
        normative_stance=NORMATIVE_FIREWALL,
    )
