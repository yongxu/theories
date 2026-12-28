#!/usr/bin/env python3
"""Audit `SpineChallengeContract.lean` and `ExtensionChallengeContract.lean` against drift.

Standalone Python 3 standard-library checker (safe under `python3 -B -O`, zero bare `assert`).
Verifies:
  1. Import hygiene (zero `Mathlib`/`Lean`/`Dao.Alignment.Quarantined`/`Dao.Core.Meta` imports;
     `SpineChallengeContract.lean` must import `Dao.Alignment.Spine`).
  2. Zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`,
     `constant`, `partial`, `implemented_by`, `extern`, `deriving ... Repr`) on comment- and
     string-scrubbed Lean source.
  3. Declaration discipline: only exact `theorem challenge_<name> : <exact statement> := @...`
     declarations are permitted (no pre-colon binders, no tactics/`by`, no helper defs/instances).
  4. Pinned JSON SHA-256 manifest (`spine_comparator_manifest.json` /
     `extension_comparator_manifest.json` as single source of truth): every pinned
     `challenge_<name>` exists in exact order with its exact target and canonicalized
     signature SHA-256, and the contract file's SHA-256 matches the pinned digest.
  5. Cross-check that every pinned target theorem exists in `formal/Dao/Alignment/Spine.lean`
     (for Tier S) or in its owning `.lean` file under `formal/Dao/` (for Tier E).

Exits 0 on clean contract(s), 1 with `file:line: <diagnostic>` lines on stderr otherwise.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from lean_source import import_lines, scrub_lean_comments_and_strings  # noqa: E402

CONTRACT_REL = "formal/Dao/Test/SpineChallengeContract.lean"
SPINE_REL = "formal/Dao/Alignment/Spine.lean"
SPINE_MANIFEST_REL = "formal/Dao/Test/spine_comparator_manifest.json"
EXTENSION_CONTRACT_REL = "formal/Dao/Test/ExtensionChallengeContract.lean"
EXTENSION_MANIFEST_REL = "formal/Dao/Test/extension_comparator_manifest.json"
EXTENSION_NAMESPACE = "Dao.Test.ExtensionChallengeContract"

ALLOWED_TOP_COMMANDS = frozenset({
    "import",
    "set_option",
    "namespace",
    "open",
    "universe",
    "end",
    "theorem",
})
ALLOWED_SET_OPTIONS = frozenset({
    "set_option autoImplicit false",
    "set_option genInjectivity false",
    "set_option backward.match.sparseCases false",
})
ALLOWED_IMPORT_PREFIXES = (
    "Init",
    "Dao.Alignment.Spine",
    "Dao.Core.",
    "Dao.Learning.Discrete.",
    "Dao.Alignment.Theory.",
    "Dao.Alignment.Governance.",
    "Dao.Alignment.Runtime.",
    "Dao.Alignment.Evidence.",
)
FORBIDDEN_MODULE_PREFIXES = (
    "Dao.Alignment.Quarantined",
    "Dao.Core.Meta",
)
FORBIDDEN_TOKENS_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|opaque|constant|partial|implemented_by|extern)\b"
)
DISALLOWED_DECL_KW_RE = re.compile(
    r"\b(def|lemma|abbrev|structure|inductive|class|instance|macro|syntax|elab|run_cmd|deriving)\b"
)
REPR_RE = re.compile(r"\bderiving\b[^\n]*\bRepr\b")
SPINE_THEOREM_RE = re.compile(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b", re.MULTILINE)
THEOREM_HEADER_RE = re.compile(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\s*:(.*)$", re.DOTALL)
THEOREM_NAME_ONLY_RE = re.compile(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b")
TARGET_EXPR_RE = re.compile(r"^@Dao\.Alignment\.Spine\.([A-Za-z_][A-Za-z0-9_']*)$")
EXTENSION_TARGET_EXPR_RE = re.compile(
    r"^@(Dao\.(?:Core|Alignment|Learning\.Discrete)\.[A-Za-z0-9_.']+\.[A-Za-z_][A-Za-z0-9_']*)$"
)
NS_OPEN_RE = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
SEC_OPEN_RE = re.compile(r"^section(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
END_RE = re.compile(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
LEADING_ATTRS_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)+")
PUBLIC_THEOREM_RE = re.compile(
    r"^(?:protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)\b"
)
_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
_REMEDIATION_CMD = "python3 -B -O formal/scripts/audit_comparator_readiness.py --write-manifest"


def _reject_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def _normalize_challenge_decl(
    challenge_decl: str,
    challenge_module: str | None,
) -> tuple[str | None, str | None]:
    """Return `(short_decl_name, error_reason)` for a manifest `challenge_decl` entry."""
    if challenge_module is not None:
        prefix = challenge_module + "."
        if not challenge_decl.startswith(prefix):
            return (
                None,
                f"challenge_decl {challenge_decl!r} does not start with challenge_module prefix {prefix!r}",
            )
        short = challenge_decl[len(prefix):]
    else:
        short = challenge_decl.rsplit(".", 1)[-1]
    if not short or "." in short:
        return None, f"invalid challenge_decl {challenge_decl!r}"
    return short, None


def load_comparator_manifest(
    repo_root: Path,
    manifest_rel: str,
    *,
    contract_rel: str,
) -> tuple[dict[str, Any] | None, list[str]]:
    """Load and strictly validate a comparator JSON manifest as the single source of truth."""
    manifest_path = repo_root / manifest_rel
    if not manifest_path.is_file():
        return (
            None,
            [
                f"{manifest_rel}:1: missing comparator manifest file "
                f"(regenerate via `{_REMEDIATION_CMD}` after review)"
            ],
        )
    try:
        data = json.loads(
            manifest_path.read_text(encoding="utf-8"),
            object_pairs_hook=_reject_duplicate_json_keys,
        )
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        return None, [f"{manifest_rel}:1: invalid JSON manifest: {exc}"]

    if not isinstance(data, dict):
        return None, [f"{manifest_rel}:1: manifest root must be a JSON object"]

    errors: list[str] = []
    contract_sha256 = data.get("contract_sha256")
    if not isinstance(contract_sha256, str) or _SHA256_HEX_RE.match(contract_sha256) is None:
        errors.append(
            f"{manifest_rel}:1: contract_sha256 must be a 64-char lowercase hex SHA-256 string"
        )

    challenge_module: str | None = None
    if "challenge_module" in data:
        raw_mod = data.get("challenge_module")
        if not isinstance(raw_mod, str) or not raw_mod:
            errors.append(f"{manifest_rel}:1: challenge_module must be a non-empty string")
        else:
            challenge_module = raw_mod

    raw_theorems = data.get("theorems")
    if not isinstance(raw_theorems, list):
        errors.append(f"{manifest_rel}:1: 'theorems' must be a JSON array")
        return None, errors
    if not raw_theorems:
        errors.append(f"{manifest_rel}:1: 'theorems' must be a non-empty JSON array")
        return None, errors

    declarations: dict[str, dict[str, str]] = {}
    seen_raw_challenges: set[str] = set()
    for idx, entry in enumerate(raw_theorems):
        if not isinstance(entry, dict):
            errors.append(f"{manifest_rel}:1: theorems[{idx}] must be a JSON object")
            continue
        c_decl = entry.get("challenge_decl")
        t_decl = entry.get("target_decl")
        sig_sha = entry.get("signature_sha256")
        if not isinstance(c_decl, str) or not c_decl:
            errors.append(
                f"{manifest_rel}:1: theorems[{idx}].challenge_decl must be a non-empty string"
            )
            continue
        if c_decl in seen_raw_challenges:
            errors.append(f"{manifest_rel}:1: duplicate challenge_decl '{c_decl}'")
            continue
        seen_raw_challenges.add(c_decl)
        short_decl, norm_err = _normalize_challenge_decl(c_decl, challenge_module)
        if norm_err is not None or short_decl is None:
            errors.append(f"{manifest_rel}:1: theorems[{idx}]: {norm_err}")
            continue
        if short_decl in declarations:
            errors.append(f"{manifest_rel}:1: duplicate challenge_decl '{short_decl}'")
            continue
        if not isinstance(t_decl, str) or not t_decl:
            errors.append(
                f"{manifest_rel}:1: theorems[{idx}].target_decl must be a non-empty string"
            )
            continue
        if not isinstance(sig_sha, str) or _SHA256_HEX_RE.match(sig_sha) is None:
            errors.append(
                f"{manifest_rel}:1: theorems[{idx}].signature_sha256 must be a 64-char lowercase hex SHA-256 string"
            )
            continue
        declarations[short_decl] = {
            "target": t_decl,
            "signature_sha256": sig_sha,
        }

    if errors or not isinstance(contract_sha256, str):
        return None, errors

    return (
        {
            "contract_rel": contract_rel,
            "file_sha256": contract_sha256,
            "declarations": declarations,
        },
        [],
    )


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonicalize_signature(sig: str) -> str:
    return re.sub(r"\s+", " ", sig.strip())


def signature_digest(sig: str) -> str:
    return sha256_bytes(canonicalize_signature(sig).encode("utf-8"))


def _is_forbidden_module(mod: str) -> bool:
    return any(mod == pref or mod.startswith(pref + ".") for pref in FORBIDDEN_MODULE_PREFIXES)


def _is_allowed_import(mod: str) -> bool:
    if mod == "Dao.Alignment.Spine":
        return True
    if _is_forbidden_module(mod):
        return False
    return any(
        mod == pref.rstrip(".") or mod.startswith(pref if pref.endswith(".") else pref + ".")
        for pref in ALLOWED_IMPORT_PREFIXES
    )


def _split_top_level_theorem_blocks(
    scrubbed: str,
) -> tuple[list[tuple[int, str]], list[tuple[int, str]], list[tuple[int, str]]]:
    """Return `(theorem_blocks, bad_top_lines, bad_set_options)` from scrubbed source.

    Each theorem block is `(start_lineno, block_text)` spanning from a column-0 `theorem`
    line up to (exclusive of) the next column-0 command line. Any non-blank indented line
    outside a `theorem` block is also reported in `bad_top_lines`.
    """
    lines = scrubbed.splitlines()
    blocks: list[tuple[int, str]] = []
    bad_top: list[tuple[int, str]] = []
    bad_opts: list[tuple[int, str]] = []

    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        stripped = line.lstrip()
        if not stripped:
            i += 1
            continue
        if len(stripped) != len(line):
            bad_top.append((i + 1, f"<indented:{stripped.split(None, 1)[0]}>"))
            i += 1
            continue
        first_word = stripped.split(None, 1)[0]
        if first_word not in ALLOWED_TOP_COMMANDS:
            bad_top.append((i + 1, first_word))
            i += 1
            continue
        if first_word == "set_option":
            norm_opt = re.sub(r"\s+", " ", stripped.strip())
            if norm_opt not in ALLOWED_SET_OPTIONS:
                bad_opts.append((i + 1, norm_opt))
            i += 1
            continue
        if first_word == "theorem":
            start = i
            i += 1
            while i < n:
                nxt = lines[i]
                nxt_s = nxt.lstrip()
                if nxt_s and len(nxt_s) == len(nxt):
                    break
                i += 1
            blocks.append((start + 1, "\n".join(lines[start:i])))
            continue
        i += 1
    return blocks, bad_top, bad_opts


def parse_contract(
    raw_text: str,
    rel_path: str = CONTRACT_REL,
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Parse and statically validate a SpineChallengeContract Lean source string."""
    errors: list[str] = []
    scrubbed = scrub_lean_comments_and_strings(raw_text)

    # 1. Import hygiene
    imports_by_line = import_lines(scrubbed)
    seen_spine = False
    for lineno, imps in sorted(imports_by_line.items()):
        for imp in imps:
            if imp == "Dao.Alignment.Spine":
                seen_spine = True
            if not _is_allowed_import(imp):
                errors.append(
                    f"{rel_path}:{lineno}: forbidden import '{imp}' in challenge contract "
                    "(only Dao.Alignment.Spine and zero-axiom Init/Dao.Core/Dao.Alignment modules allowed)"
                )
    if not seen_spine:
        errors.append(f"{rel_path}:1: challenge contract must import 'Dao.Alignment.Spine'")

    # 2. Forbidden tokens, disallowed declaration keywords, and top-level structure
    blocks, hygiene_errors = _check_common_hygiene(scrubbed, rel_path)
    errors.extend(hygiene_errors)

    parsed: dict[str, dict[str, Any]] = {}
    for start_line, block in blocks:
        m = THEOREM_HEADER_RE.match(block)
        if m is None:
            name_m = THEOREM_NAME_ONLY_RE.match(block)
            bad_name = name_m.group(1) if name_m else "<unnamed>"
            errors.append(
                f"{rel_path}:{start_line}: theorem '{bad_name}' must declare an explicit "
                "post-colon type signature with no pre-colon binders (`theorem challenge_<name> : <type> := ...`)"
            )
            continue

        decl_name = m.group(1)
        rest = m.group(2)
        if not decl_name.startswith("challenge_"):
            errors.append(
                f"{rel_path}:{start_line}: declaration '{decl_name}' must start with 'challenge_'"
            )
            continue
        if decl_name in parsed:
            errors.append(f"{rel_path}:{start_line}: duplicate declaration '{decl_name}'")
            continue

        assign_idx = rest.rfind(":=")
        if assign_idx == -1:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' is missing ':= @Dao.Alignment.Spine.<name>'"
            )
            continue

        sig_text = rest[:assign_idx].strip()
        body_text = rest[assign_idx + 2:].strip()
        if not sig_text:
            errors.append(f"{rel_path}:{start_line}: theorem '{decl_name}' has empty type signature")
            continue

        expected_target_short = decl_name[len("challenge_"):]
        tm = TARGET_EXPR_RE.match(body_text)
        if tm is None:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' body must be exact "
                f"'@Dao.Alignment.Spine.{expected_target_short}', got {body_text!r}"
            )
            continue
        actual_target_short = tm.group(1)
        if actual_target_short != expected_target_short:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' binds '@Dao.Alignment.Spine.{actual_target_short}' "
                f"instead of '@Dao.Alignment.Spine.{expected_target_short}'"
            )
            continue

        parsed[decl_name] = {
            "line": start_line,
            "target": f"Dao.Alignment.Spine.{actual_target_short}",
            "target_short": actual_target_short,
            "signature_sha256": signature_digest(sig_text),
        }

    if not parsed:
        errors.append(f"{rel_path}:1: no valid `theorem challenge_*` declarations found")

    return parsed, errors


def _collect_public_theorems(scrubbed: str) -> set[str]:
    """Collect fully-qualified non-private `theorem`/`lemma` names from scrubbed Lean source."""
    fqns: set[str] = set()
    stack: list[tuple[str, list[str]]] = []
    for raw_line in scrubbed.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_ns = NS_OPEN_RE.match(line)
        if m_ns is not None:
            stack.append(("ns", m_ns.group(1).split(".")))
            continue
        m_sec = SEC_OPEN_RE.match(line)
        if m_sec is not None:
            sec_name = m_sec.group(1)
            stack.append(("sec", sec_name.split(".") if sec_name else []))
            continue
        m_end = END_RE.match(line)
        if m_end is not None:
            end_name = m_end.group(1)
            if not stack:
                continue
            if end_name is None:
                stack.pop()
            else:
                end_parts = end_name.split(".")
                for idx in range(len(stack) - 1, -1, -1):
                    if stack[idx][1] == end_parts:
                        del stack[idx:]
                        break
            continue
        stripped = LEADING_ATTRS_RE.sub("", line)
        if stripped.startswith("private "):
            continue
        m_thm = PUBLIC_THEOREM_RE.match(stripped)
        if m_thm is not None:
            decl_parts = m_thm.group(1).split(".")
            active_ns = [p for kind, parts in stack if kind == "ns" for p in parts]
            fqns.add(".".join(active_ns + decl_parts))
    return fqns


def resolve_owning_module(repo_root: Path, target_fqn: str) -> tuple[str | None, Path | None]:
    """Resolve a Lean target FQN (`Dao.(Core|Alignment|Learning.Discrete)...`) to its owning `(module, .lean Path)`."""
    parts = target_fqn.split(".")
    if len(parts) < 4 or parts[0] != "Dao":
        return None, None
    if parts[1] in ("Core", "Alignment"):
        min_mod_len = 3
    elif parts[1] == "Learning" and len(parts) >= 5 and parts[2] == "Discrete":
        min_mod_len = 4
    else:
        return None, None
    dao_root = (repo_root / "formal" / "Dao").resolve()
    for k in range(len(parts) - 1, min_mod_len - 1, -1):
        mod_parts = parts[:k]
        cand = (repo_root / "formal" / Path(*mod_parts).with_suffix(".lean")).resolve()
        try:
            cand.relative_to(dao_root)
        except ValueError:
            continue
        if cand.is_file():
            return ".".join(mod_parts), cand
    return None, None


def _check_common_hygiene(
    scrubbed: str,
    rel_path: str,
) -> tuple[list[tuple[int, str]], list[str]]:
    """Run shared forbidden-token / declaration-keyword / top-level checks on scrubbed source."""
    errors: list[str] = []
    for lineno, line in enumerate(scrubbed.splitlines(), start=1):
        for m in FORBIDDEN_TOKENS_RE.finditer(line):
            errors.append(f"{rel_path}:{lineno}: forbidden token '{m.group(1)}'")
        for m in DISALLOWED_DECL_KW_RE.finditer(line):
            errors.append(
                f"{rel_path}:{lineno}: disallowed declaration keyword '{m.group(1)}' "
                "(challenge contract may only contain `theorem challenge_*` bindings)"
            )
        if REPR_RE.search(line):
            errors.append(f"{rel_path}:{lineno}: forbidden 'deriving Repr' in zero-axiom contract")

    blocks, bad_top, bad_opts = _split_top_level_theorem_blocks(scrubbed)
    for lineno, word in bad_top:
        errors.append(
            f"{rel_path}:{lineno}: disallowed top-level command '{word}' in challenge contract"
        )
    for lineno, opt in bad_opts:
        errors.append(
            f"{rel_path}:{lineno}: disallowed set_option '{opt}' in challenge contract"
        )
    return blocks, errors


def parse_extension_contract(
    raw_text: str,
    rel_path: str = EXTENSION_CONTRACT_REL,
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Parse and statically validate an ExtensionChallengeContract Lean source string."""
    errors: list[str] = []
    scrubbed = scrub_lean_comments_and_strings(raw_text)

    # 1. Import hygiene
    imports_by_line = import_lines(scrubbed)
    seen_dao = False
    for lineno, imps in sorted(imports_by_line.items()):
        for imp in imps:
            if imp.startswith("Dao."):
                seen_dao = True
            if imp == "Dao.Alignment.Spine" or imp.startswith("Dao.Alignment.Spine."):
                errors.append(
                    f"{rel_path}:{lineno}: forbidden import '{imp}' in extension challenge contract "
                    "(Tier E must pin owning modules directly without importing Dao.Alignment.Spine)"
                )
            elif not _is_allowed_import(imp):
                errors.append(
                    f"{rel_path}:{lineno}: forbidden import '{imp}' in extension challenge contract "
                    "(only zero-axiom Init/Dao.Core/Dao.Learning.Discrete/Dao.Alignment modules allowed)"
                )
    if not seen_dao:
        errors.append(
            f"{rel_path}:1: extension challenge contract must import at least one zero-axiom 'Dao.*' module"
        )

    # 2. Namespace discipline
    norm_lines = {" ".join(line.strip().split()) for line in scrubbed.splitlines()}
    if f"namespace {EXTENSION_NAMESPACE}" not in norm_lines:
        errors.append(
            f"{rel_path}:1: expected 'namespace {EXTENSION_NAMESPACE}' declaration"
        )
    if f"end {EXTENSION_NAMESPACE}" not in norm_lines:
        errors.append(
            f"{rel_path}:1: expected 'end {EXTENSION_NAMESPACE}' declaration"
        )

    # 3. Shared forbidden-token, declaration-keyword, and top-level hygiene
    blocks, hygiene_errors = _check_common_hygiene(scrubbed, rel_path)
    errors.extend(hygiene_errors)

    parsed: dict[str, dict[str, Any]] = {}
    seen_targets: dict[str, str] = {}
    for start_line, block in blocks:
        m = THEOREM_HEADER_RE.match(block)
        if m is None:
            name_m = THEOREM_NAME_ONLY_RE.match(block)
            bad_name = name_m.group(1) if name_m else "<unnamed>"
            errors.append(
                f"{rel_path}:{start_line}: theorem '{bad_name}' must declare an explicit "
                "post-colon type signature with no pre-colon binders (`theorem challenge_<name> : <type> := ...`)"
            )
            continue

        decl_name = m.group(1)
        rest = m.group(2)
        if not decl_name.startswith("challenge_"):
            errors.append(
                f"{rel_path}:{start_line}: declaration '{decl_name}' must start with 'challenge_'"
            )
            continue
        if decl_name in parsed:
            errors.append(f"{rel_path}:{start_line}: duplicate declaration '{decl_name}'")
            continue

        assign_idx = rest.rfind(":=")
        if assign_idx == -1:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' is missing "
                "':= @Dao.(Core|Learning.Discrete|Alignment).<module>.<name>'"
            )
            continue

        sig_text = rest[:assign_idx].strip()
        body_text = rest[assign_idx + 2:].strip()
        if not sig_text:
            errors.append(f"{rel_path}:{start_line}: theorem '{decl_name}' has empty type signature")
            continue

        tm = EXTENSION_TARGET_EXPR_RE.match(body_text)
        if tm is None:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' body must be exact "
                f"'@Dao.(Core|Learning.Discrete|Alignment).<module>.<name>', got {body_text!r}"
            )
            continue
        target_fqn = tm.group(1)
        if target_fqn.startswith("Dao.Alignment.Spine."):
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' targets forbidden Spine wrapper "
                f"'{target_fqn}' (Tier E must pin owning modules directly)"
            )
            continue
        if _is_forbidden_module(target_fqn):
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' targets forbidden module "
                f"'{target_fqn}'"
            )
            continue
        if target_fqn in seen_targets:
            errors.append(
                f"{rel_path}:{start_line}: duplicate target '{target_fqn}' "
                f"(already bound by '{seen_targets[target_fqn]}')"
            )
            continue
        seen_targets[target_fqn] = decl_name

        parsed[decl_name] = {
            "line": start_line,
            "target": target_fqn,
            "target_short": target_fqn.rsplit(".", 1)[1],
            "signature_sha256": signature_digest(sig_text),
        }

    if not parsed:
        errors.append(f"{rel_path}:1: no valid `theorem challenge_*` declarations found")

    return parsed, errors


def build_extension_manifest(
    raw_text: str,
    rel_path: str = EXTENSION_CONTRACT_REL,
) -> tuple[dict[str, Any], list[str]]:
    parsed, errors = parse_extension_contract(raw_text, rel_path=rel_path)
    manifest: dict[str, Any] = {
        "contract_rel": rel_path,
        "file_sha256": sha256_bytes(raw_text.encode("utf-8")),
        "declarations": {
            name: {
                "target": info["target"],
                "signature_sha256": info["signature_sha256"],
            }
            for name, info in parsed.items()
        },
    }
    return manifest, errors


def check_extension_targets(
    repo_root: Path,
    parsed: dict[str, dict[str, Any]],
    rel_path: str,
) -> list[str]:
    """Verify every target declaration exists as a public theorem/lemma in its owning `.lean` file."""
    errors: list[str] = []
    cache: dict[Path, set[str]] = {}
    for decl_name, info in parsed.items():
        target = info["target"]
        mod_name, mod_path = resolve_owning_module(repo_root, target)
        if mod_name is None or mod_path is None:
            errors.append(
                f"{rel_path}:{info['line']}: owning `.lean` file under formal/Dao/ not found "
                f"for target '{target}' ('{decl_name}')"
            )
            continue
        if _is_forbidden_module(mod_name):
            errors.append(
                f"{rel_path}:{info['line']}: owning module '{mod_name}' is forbidden for '{decl_name}'"
            )
            continue
        if mod_path not in cache:
            scrubbed = scrub_lean_comments_and_strings(mod_path.read_text(encoding="utf-8"))
            cache[mod_path] = _collect_public_theorems(scrubbed)
        if target not in cache[mod_path]:
            try:
                disp_mod = mod_path.relative_to(repo_root.resolve()).as_posix()
            except ValueError:
                disp_mod = str(mod_path)
            errors.append(
                f"{rel_path}:{info['line']}: target theorem '{target}' for '{decl_name}' "
                f"not found as a public theorem/lemma in {disp_mod}"
            )
    return errors


def check_extension_contract_text(
    raw_text: str,
    *,
    rel_path: str = EXTENSION_CONTRACT_REL,
    manifest: dict[str, Any] | None = None,
    repo_root: Path | None = None,
) -> list[str]:
    if manifest is None:
        default_root = repo_root if repo_root is not None else Path(__file__).resolve().parents[2]
        pin, load_errors = load_comparator_manifest(
            default_root,
            EXTENSION_MANIFEST_REL,
            contract_rel=rel_path,
        )
        if load_errors or pin is None:
            return load_errors
    else:
        pin = manifest
    parsed, errors = parse_extension_contract(raw_text, rel_path=rel_path)

    expected_decls: dict[str, dict[str, str]] = pin.get("declarations", {})
    for name, exp in expected_decls.items():
        if name not in parsed:
            errors.append(
                f"{rel_path}:1: missing pinned extension challenge binding '{name}' -> '{exp['target']}'"
            )
            continue
        got = parsed[name]
        if got["target"] != exp["target"]:
            errors.append(
                f"{rel_path}:{got['line']}: pinned extension binding '{name}' targets '{got['target']}', "
                f"expected '{exp['target']}'"
            )
        if got["signature_sha256"] != exp["signature_sha256"]:
            errors.append(
                f"{rel_path}:{got['line']}: signature drift on '{name}' "
                f"(got {got['signature_sha256'][:16]}..., pinned {exp['signature_sha256'][:16]}...)"
            )

    for name, got in parsed.items():
        if name not in expected_decls:
            errors.append(
                f"{rel_path}:{got['line']}: unpinned extension challenge declaration '{name}' "
                f"(update {EXTENSION_MANIFEST_REL} via `{_REMEDIATION_CMD}` after review)"
            )

    actual_order = list(parsed.keys())
    expected_order = list(expected_decls.keys())
    if set(actual_order) == set(expected_order) and actual_order != expected_order:
        errors.append(
            f"{rel_path}:1: extension theorem declaration order does not match {EXTENSION_MANIFEST_REL}"
        )

    expected_file_sha = pin.get("file_sha256", "")
    actual_file_sha = sha256_bytes(raw_text.encode("utf-8"))
    if actual_file_sha != expected_file_sha:
        errors.append(
            f"{rel_path}:1: extension contract file SHA-256 drift "
            f"(got {actual_file_sha[:16]}..., pinned {expected_file_sha[:16]}...; "
            f"if reviewed, run `{_REMEDIATION_CMD}`)"
        )

    if repo_root is not None:
        errors.extend(check_extension_targets(repo_root, parsed, rel_path))

    return errors


def check_extension_repo(
    repo_root: Path,
    *,
    contract_path: Path | None = None,
    manifest: dict[str, Any] | None = None,
    check_targets: bool = True,
) -> list[str]:
    target_contract = (
        contract_path if contract_path is not None else (repo_root / EXTENSION_CONTRACT_REL)
    )
    if not target_contract.is_file():
        return [f"{EXTENSION_CONTRACT_REL}:1: missing extension challenge contract file"]
    try:
        rel_path = target_contract.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        rel_path = str(target_contract)
    if manifest is None:
        pin, load_errors = load_comparator_manifest(
            repo_root,
            EXTENSION_MANIFEST_REL,
            contract_rel=rel_path,
        )
        if load_errors or pin is None:
            return load_errors
    else:
        pin = manifest
    raw_text = target_contract.read_text(encoding="utf-8")
    return check_extension_contract_text(
        raw_text,
        rel_path=rel_path,
        manifest=pin,
        repo_root=repo_root if check_targets else None,
    )


def build_manifest(raw_text: str, rel_path: str = CONTRACT_REL) -> tuple[dict[str, Any], list[str]]:
    parsed, errors = parse_contract(raw_text, rel_path=rel_path)
    manifest: dict[str, Any] = {
        "contract_rel": rel_path,
        "file_sha256": sha256_bytes(raw_text.encode("utf-8")),
        "declarations": {
            name: {
                "target": info["target"],
                "signature_sha256": info["signature_sha256"],
            }
            for name, info in parsed.items()
        },
    }
    return manifest, errors


def check_spine_targets(
    spine_path: Path,
    parsed: dict[str, dict[str, Any]],
    rel_path: str,
) -> list[str]:
    if not spine_path.is_file():
        return [f"{SPINE_REL}:1: missing Spine.lean for target cross-check"]
    spine_scrubbed = scrub_lean_comments_and_strings(spine_path.read_text(encoding="utf-8"))
    spine_theorems = set(SPINE_THEOREM_RE.findall(spine_scrubbed))
    errors: list[str] = []
    for decl_name, info in parsed.items():
        short = info["target_short"]
        if short not in spine_theorems:
            errors.append(
                f"{rel_path}:{info['line']}: target theorem 'Dao.Alignment.Spine.{short}' "
                f"for '{decl_name}' not found in {SPINE_REL}"
            )
    return errors


def check_contract_text(
    raw_text: str,
    *,
    rel_path: str = CONTRACT_REL,
    manifest: dict[str, Any] | None = None,
    spine_path: Path | None = None,
) -> list[str]:
    if manifest is None:
        default_root = Path(__file__).resolve().parents[2]
        pin, load_errors = load_comparator_manifest(
            default_root,
            SPINE_MANIFEST_REL,
            contract_rel=rel_path,
        )
        if load_errors or pin is None:
            return load_errors
    else:
        pin = manifest
    parsed, errors = parse_contract(raw_text, rel_path=rel_path)

    expected_decls: dict[str, dict[str, str]] = pin.get("declarations", {})
    for name, exp in expected_decls.items():
        if name not in parsed:
            errors.append(
                f"{rel_path}:1: missing pinned challenge binding '{name}' -> '{exp['target']}'"
            )
            continue
        got = parsed[name]
        if got["target"] != exp["target"]:
            errors.append(
                f"{rel_path}:{got['line']}: pinned binding '{name}' targets '{got['target']}', "
                f"expected '{exp['target']}'"
            )
        if got["signature_sha256"] != exp["signature_sha256"]:
            errors.append(
                f"{rel_path}:{got['line']}: signature drift on '{name}' "
                f"(got {got['signature_sha256'][:16]}..., pinned {exp['signature_sha256'][:16]}...)"
            )

    for name, got in parsed.items():
        if name not in expected_decls:
            errors.append(
                f"{rel_path}:{got['line']}: unpinned challenge declaration '{name}' "
                f"(update {SPINE_MANIFEST_REL} via `{_REMEDIATION_CMD}` after review)"
            )

    actual_order = list(parsed.keys())
    expected_order = list(expected_decls.keys())
    if set(actual_order) == set(expected_order) and actual_order != expected_order:
        errors.append(
            f"{rel_path}:1: theorem declaration order does not match {SPINE_MANIFEST_REL}"
        )

    expected_file_sha = pin.get("file_sha256", "")
    actual_file_sha = sha256_bytes(raw_text.encode("utf-8"))
    if actual_file_sha != expected_file_sha:
        errors.append(
            f"{rel_path}:1: contract file SHA-256 drift "
            f"(got {actual_file_sha[:16]}..., pinned {expected_file_sha[:16]}...; "
            f"if reviewed, run `{_REMEDIATION_CMD}`)"
        )

    if spine_path is not None:
        errors.extend(check_spine_targets(spine_path, parsed, rel_path))

    return errors


def check_repo(
    repo_root: Path,
    *,
    contract_path: Path | None = None,
    manifest: dict[str, Any] | None = None,
    check_spine: bool = True,
) -> list[str]:
    target_contract = contract_path if contract_path is not None else (repo_root / CONTRACT_REL)
    if not target_contract.is_file():
        return [f"{CONTRACT_REL}:1: missing challenge contract file"]
    try:
        rel_path = target_contract.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        rel_path = str(target_contract)
    if manifest is None:
        pin, load_errors = load_comparator_manifest(
            repo_root,
            SPINE_MANIFEST_REL,
            contract_rel=rel_path,
        )
        if load_errors or pin is None:
            return load_errors
    else:
        pin = manifest
    raw_text = target_contract.read_text(encoding="utf-8")
    spine_path = (repo_root / SPINE_REL) if check_spine else None
    return check_contract_text(
        raw_text,
        rel_path=rel_path,
        manifest=pin,
        spine_path=spine_path,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--contract", type=Path, default=None)
    parser.add_argument("--extension-contract", type=Path, default=None)
    parser.add_argument(
        "--skip-spine-check",
        action="store_true",
        help="skip cross-checking target theorem existence in formal/Dao/Alignment/Spine.lean",
    )
    parser.add_argument(
        "--skip-target-check",
        action="store_true",
        help="skip cross-checking extension target existence in owning formal/Dao/**/*.lean files",
    )
    parser.add_argument(
        "--print-manifest",
        action="store_true",
        help="print JSON manifest computed from the spine contract file and exit",
    )
    parser.add_argument(
        "--print-extension-manifest",
        action="store_true",
        help="print JSON manifest computed from the extension contract file and exit",
    )
    parser.add_argument(
        "--spine-only",
        action="store_true",
        help="check only formal/Dao/Test/SpineChallengeContract.lean",
    )
    parser.add_argument(
        "--extension-only",
        action="store_true",
        help="check only formal/Dao/Test/ExtensionChallengeContract.lean",
    )
    parser.add_argument(
        "--require-extension",
        action="store_true",
        help="fail if formal/Dao/Test/ExtensionChallengeContract.lean is missing",
    )
    parser.add_argument("--quiet", action="store_true", help="suppress success summary on stdout")
    args = parser.parse_args(argv)

    repo_root = args.root.resolve()
    contract_path = args.contract.resolve() if args.contract is not None else (repo_root / CONTRACT_REL)
    ext_contract_path = (
        args.extension_contract.resolve()
        if args.extension_contract is not None
        else (repo_root / EXTENSION_CONTRACT_REL)
    )

    if args.print_manifest:
        if not contract_path.is_file():
            print(f"{CONTRACT_REL}:1: missing challenge contract file", file=sys.stderr)
            return 1
        manifest, errs = build_manifest(contract_path.read_text(encoding="utf-8"))
        if errs:
            for err in errs:
                print(err, file=sys.stderr)
            return 1
        print(json.dumps(manifest, indent=4))
        return 0

    if args.print_extension_manifest:
        if not ext_contract_path.is_file():
            print(
                f"{EXTENSION_CONTRACT_REL}:1: missing extension challenge contract file",
                file=sys.stderr,
            )
            return 1
        manifest, errs = build_extension_manifest(ext_contract_path.read_text(encoding="utf-8"))
        if errs:
            for err in errs:
                print(err, file=sys.stderr)
            return 1
        print(json.dumps(manifest, indent=4))
        return 0

    errors: list[str] = []
    check_spine_contract = not args.extension_only
    ext_manifest_path = repo_root / EXTENSION_MANIFEST_REL
    should_check_ext = (
        not args.spine_only
        and (
            args.extension_only
            or args.require_extension
            or args.extension_contract is not None
            or ext_contract_path.is_file()
            or ext_manifest_path.is_file()
        )
    )

    spine_pin: dict[str, Any] | None = None
    if check_spine_contract:
        if not contract_path.is_file():
            errors.append(f"{CONTRACT_REL}:1: missing challenge contract file")
        else:
            spine_pin, load_errs = load_comparator_manifest(
                repo_root,
                SPINE_MANIFEST_REL,
                contract_rel=CONTRACT_REL,
            )
            if load_errs or spine_pin is None:
                errors.extend(load_errs)
            else:
                errors.extend(
                    check_repo(
                        repo_root,
                        contract_path=contract_path,
                        manifest=spine_pin,
                        check_spine=not args.skip_spine_check,
                    )
                )

    ext_pin: dict[str, Any] | None = None
    if should_check_ext:
        if not ext_contract_path.is_file():
            errors.append(f"{EXTENSION_CONTRACT_REL}:1: missing extension challenge contract file")
        else:
            ext_pin, load_errs = load_comparator_manifest(
                repo_root,
                EXTENSION_MANIFEST_REL,
                contract_rel=EXTENSION_CONTRACT_REL,
            )
            if load_errs or ext_pin is None:
                errors.extend(load_errs)
            else:
                errors.extend(
                    check_extension_repo(
                        repo_root,
                        contract_path=ext_contract_path,
                        manifest=ext_pin,
                        check_targets=not args.skip_target_check,
                    )
                )

    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1
    if not args.quiet:
        if check_spine_contract and spine_pin is not None:
            count = len(spine_pin.get("declarations", {}))
            sha = spine_pin.get("file_sha256", "")[:16]
            print(f"OK: {CONTRACT_REL} ({count} pinned flagship spine bindings, sha256={sha}...)")
        if should_check_ext and ext_pin is not None:
            ecount = len(ext_pin.get("declarations", {}))
            esha = ext_pin.get("file_sha256", "")[:16]
            print(
                f"OK: {EXTENSION_CONTRACT_REL} ({ecount} pinned extension bindings, sha256={esha}...)"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
