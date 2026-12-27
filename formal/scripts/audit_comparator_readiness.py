#!/usr/bin/env python3
"""Audit Palomar/Comparator readiness for pinned Tier-S (`Spine`) and Tier-E (`Extension`) theorems.

Standalone Python 3.11+ standard-library checker (safe under `python3 -B -O`, zero bare `assert`).
Builds directly on `formal/scripts/check_spine_contract.py` (zero duplication) and cross-checks:
  1. `formal/Dao/Test/SpineChallengeContract.lean` passes all structural, hygiene, namespace,
     and `formal/Dao/Alignment/Spine.lean` target checks (and in `--check` mode, matches the
     pinned JSON manifest SHA-256, per-theorem digests, and order via `check_spine_contract.check_repo`).
  2. `formal/Dao/Test/spine_comparator_manifest.json` (single source of truth) matches:
       - `schema_version == "dao-comparator-manifest-v1"`
       - `challenge_module == "Dao.Test.SpineChallengeContract"`
       - `solution_module == "Dao.Alignment.Spine"`
       - `allowed_axioms == []` (strict `#[]` zero-axiom policy)
       - `lean_toolchain` == `formal/lean-toolchain`
       - `contract_sha256` == SHA-256 of `formal/Dao/Test/SpineChallengeContract.lean`
       - `theorems`: exact ordered list of all `{challenge_decl, target_decl, signature_sha256}`
         entries matching `SpineChallengeContract.lean`.
  3. `formal/layers.toml` lists `Dao.Alignment.Spine` in `policy.zero_axiom_prefixes` (and tier
     `"spine"` when `policy.prefix_tiers` is present), and NOT in `policy.exclude_zero_axiom`
     or `policy.quarantined_modules`.
  4. When `formal/Dao/Test/ExtensionChallengeContract.lean` exists (or is required/manifest exists),
     also validates companion `formal/Dao/Test/extension_comparator_manifest.json` with schema
     `"dao-extension-comparator-manifest-v1"` and zero-axiom policy for every owning module.

Modes:
  --check (default)  : verify manifest(s) and readiness invariants, print PASS/FAIL summary, exit 0/1.
  --write-manifest   : validate structural/hygiene/target/policy/toolchain/namespace invariants
                       without requiring the old JSON manifest SHA-256 to match, then deterministically
                       regenerate `spine_comparator_manifest.json` and (when present)
                       `extension_comparator_manifest.json` (`--write` kept as alias).
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import tomllib
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_spine_contract as csc  # noqa: E402

SCHEMA_VERSION = "dao-comparator-manifest-v1"
CHALLENGE_MODULE = "Dao.Test.SpineChallengeContract"
SOLUTION_MODULE = "Dao.Alignment.Spine"

EXTENSION_SCHEMA_VERSION = "dao-extension-comparator-manifest-v1"
EXTENSION_CHALLENGE_MODULE = "Dao.Test.ExtensionChallengeContract"

MANIFEST_REL = csc.SPINE_MANIFEST_REL
EXTENSION_MANIFEST_REL = csc.EXTENSION_MANIFEST_REL
TOOLCHAIN_REL = "formal/lean-toolchain"
LAYERS_REL = "formal/layers.toml"

REQUIRED_TOP_KEYS = (
    "schema_version",
    "challenge_module",
    "solution_module",
    "allowed_axioms",
    "lean_toolchain",
    "contract_sha256",
    "theorems",
)
REQUIRED_THEOREM_KEYS = (
    "challenge_decl",
    "target_decl",
    "signature_sha256",
)
EXTENSION_REQUIRED_TOP_KEYS = (
    "schema_version",
    "challenge_module",
    "solution_modules",
    "allowed_axioms",
    "lean_toolchain",
    "contract_sha256",
    "theorems",
)
EXTENSION_REQUIRED_THEOREM_KEYS = (
    "challenge_decl",
    "target_decl",
    "target_module",
    "signature_sha256",
)


def _display_rel(path: Path, repo_root: Path, fallback: str) -> str:
    try:
        return path.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        return fallback


def read_lean_toolchain(repo_root: Path) -> tuple[str | None, list[str]]:
    toolchain_path = repo_root / TOOLCHAIN_REL
    if not toolchain_path.is_file():
        return None, [f"{TOOLCHAIN_REL}:1: missing lean-toolchain file"]
    try:
        raw = toolchain_path.read_text(encoding="utf-8")
    except OSError as exc:
        return None, [f"{TOOLCHAIN_REL}:1: failed to read lean-toolchain: {exc}"]
    lines = [line.strip() for line in raw.splitlines() if line.strip()]
    if len(lines) != 1:
        return None, [
            f"{TOOLCHAIN_REL}:1: expected exactly 1 non-empty toolchain line, got {len(lines)}"
        ]
    return lines[0], []


def check_layers_policy(repo_root: Path) -> list[str]:
    layers_path = repo_root / LAYERS_REL
    if not layers_path.is_file():
        return [f"{LAYERS_REL}:1: missing layers.toml policy file"]
    try:
        data = tomllib.loads(layers_path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        return [f"{LAYERS_REL}:1: failed to parse layers.toml: {exc}"]

    policy = data.get("policy")
    if not isinstance(policy, dict):
        return [f"{LAYERS_REL}:1: missing [policy] table"]

    errors: list[str] = []
    zero_prefixes = policy.get("zero_axiom_prefixes")
    if not isinstance(zero_prefixes, list) or not all(isinstance(x, str) for x in zero_prefixes):
        errors.append(f"{LAYERS_REL}:1: policy.zero_axiom_prefixes must be a list of strings")
    elif SOLUTION_MODULE not in zero_prefixes:
        errors.append(
            f"{LAYERS_REL}:1: '{SOLUTION_MODULE}' is missing from policy.zero_axiom_prefixes"
        )

    exclude_zero = policy.get("exclude_zero_axiom")
    if not isinstance(exclude_zero, list) or not all(isinstance(x, str) for x in exclude_zero):
        errors.append(f"{LAYERS_REL}:1: policy.exclude_zero_axiom must be a list of strings")
    elif SOLUTION_MODULE in exclude_zero:
        errors.append(
            f"{LAYERS_REL}:1: '{SOLUTION_MODULE}' must NOT appear in policy.exclude_zero_axiom"
        )

    quarantined = policy.get("quarantined_modules")
    if quarantined is not None:
        if not isinstance(quarantined, list) or not all(isinstance(x, str) for x in quarantined):
            errors.append(f"{LAYERS_REL}:1: policy.quarantined_modules must be a list of strings")
        elif SOLUTION_MODULE in quarantined:
            errors.append(
                f"{LAYERS_REL}:1: '{SOLUTION_MODULE}' must NOT appear in policy.quarantined_modules"
            )

    prefix_tiers = policy.get("prefix_tiers")
    if prefix_tiers is not None:
        if not isinstance(prefix_tiers, dict):
            errors.append(f"{LAYERS_REL}:1: policy.prefix_tiers must be a table")
        elif prefix_tiers.get(SOLUTION_MODULE) != "spine":
            errors.append(
                f"{LAYERS_REL}:1: '{SOLUTION_MODULE}' must have tier 'spine' in policy.prefix_tiers"
            )

    return errors


def _matches_prefix(mod: str, prefix: str) -> bool:
    return mod == prefix or mod.startswith(prefix + ".")


def check_extension_layers_policy(repo_root: Path, solution_modules: list[str]) -> list[str]:
    """Verify every extension owning module is covered by zero-axiom policy and not excluded."""
    layers_path = repo_root / LAYERS_REL
    if not layers_path.is_file():
        return [f"{LAYERS_REL}:1: missing layers.toml policy file"]
    try:
        data = tomllib.loads(layers_path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        return [f"{LAYERS_REL}:1: failed to parse layers.toml: {exc}"]

    policy = data.get("policy")
    if not isinstance(policy, dict):
        return [f"{LAYERS_REL}:1: missing [policy] table"]

    errors: list[str] = []
    zero_prefixes = policy.get("zero_axiom_prefixes")
    exclude_zero = policy.get("exclude_zero_axiom")
    quarantined = policy.get("quarantined_modules")

    if not isinstance(zero_prefixes, list) or not all(isinstance(x, str) for x in zero_prefixes):
        errors.append(f"{LAYERS_REL}:1: policy.zero_axiom_prefixes must be a list of strings")
        zero_prefixes = []
    if not isinstance(exclude_zero, list) or not all(isinstance(x, str) for x in exclude_zero):
        errors.append(f"{LAYERS_REL}:1: policy.exclude_zero_axiom must be a list of strings")
        exclude_zero = []
    if quarantined is not None and (
        not isinstance(quarantined, list) or not all(isinstance(x, str) for x in quarantined)
    ):
        errors.append(f"{LAYERS_REL}:1: policy.quarantined_modules must be a list of strings")
        quarantined = []
    quarantined_list = quarantined if isinstance(quarantined, list) else []

    for mod in solution_modules:
        if not any(_matches_prefix(mod, pref) for pref in zero_prefixes):
            errors.append(
                f"{LAYERS_REL}:1: extension module '{mod}' is not covered by policy.zero_axiom_prefixes"
            )
        if mod in exclude_zero:
            errors.append(
                f"{LAYERS_REL}:1: extension module '{mod}' must NOT appear in policy.exclude_zero_axiom"
            )
        if mod in quarantined_list:
            errors.append(
                f"{LAYERS_REL}:1: extension module '{mod}' must NOT appear in policy.quarantined_modules"
            )
    return errors


def _build_theorems_list(declarations: dict[str, dict[str, str]]) -> list[dict[str, str]]:
    return [
        {
            "challenge_decl": f"{CHALLENGE_MODULE}.{short_name}",
            "target_decl": info["target"],
            "signature_sha256": info["signature_sha256"],
        }
        for short_name, info in declarations.items()
    ]


def _dedup_errors(errors: list[str]) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for err in errors:
        if err not in seen:
            seen.add(err)
            out.append(err)
    return out


def compute_expected_extension_manifest(
    repo_root: Path,
    *,
    contract_path: Path | None = None,
    check_targets: bool = True,
) -> tuple[dict[str, Any] | None, list[str]]:
    """Validate structural/hygiene/target/policy/toolchain invariants and compute extension manifest."""
    errors: list[str] = []
    target_contract = (
        contract_path if contract_path is not None else (repo_root / csc.EXTENSION_CONTRACT_REL)
    )
    rel_contract = _display_rel(target_contract, repo_root, csc.EXTENSION_CONTRACT_REL)

    toolchain, tc_errors = read_lean_toolchain(repo_root)
    errors.extend(tc_errors)

    if not target_contract.is_file():
        errors.append(f"{csc.EXTENSION_CONTRACT_REL}:1: missing extension challenge contract file")
        return None, errors

    try:
        raw_bytes = target_contract.read_bytes()
        raw_text = raw_bytes.decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        errors.append(f"{rel_contract}:1: failed to read UTF-8 extension contract file: {exc}")
        return None, errors

    parsed, parse_errs = csc.parse_extension_contract(raw_text, rel_path=rel_contract)
    errors.extend(parse_errs)

    if check_targets:
        errors.extend(csc.check_extension_targets(repo_root, parsed, rel_contract))

    file_sha256 = csc.sha256_bytes(raw_bytes)
    utf8_sha256 = csc.sha256_bytes(raw_text.encode("utf-8"))
    if file_sha256 != utf8_sha256:
        errors.append(
            f"{rel_contract}:1: raw byte SHA-256 ({file_sha256[:16]}...) differs from "
            f"UTF-8 decoded SHA-256 ({utf8_sha256[:16]}...)"
        )

    theorems: list[dict[str, str]] = []
    solution_modules_set: set[str] = set()
    for short_name, info in parsed.items():
        t_decl = info["target"]
        mod_name, _mod_path = csc.resolve_owning_module(repo_root, t_decl)
        if mod_name is None:
            if check_targets:
                mod_name = ""
            else:
                mod_name = t_decl.rsplit(".", 1)[0]
        if mod_name:
            solution_modules_set.add(mod_name)
        theorems.append({
            "challenge_decl": f"{EXTENSION_CHALLENGE_MODULE}.{short_name}",
            "target_decl": t_decl,
            "target_module": mod_name,
            "signature_sha256": info["signature_sha256"],
        })

    solution_modules = sorted(solution_modules_set)
    errors.extend(check_extension_layers_policy(repo_root, solution_modules))

    expected: dict[str, Any] = {
        "schema_version": EXTENSION_SCHEMA_VERSION,
        "challenge_module": EXTENSION_CHALLENGE_MODULE,
        "solution_modules": solution_modules,
        "allowed_axioms": [],
        "lean_toolchain": toolchain if toolchain is not None else "",
        "contract_sha256": file_sha256,
        "theorems": theorems,
    }
    return expected, _dedup_errors(errors)


def validate_extension_manifest_data(
    manifest: Any,
    expected: dict[str, Any],
    *,
    manifest_rel: str = EXTENSION_MANIFEST_REL,
) -> list[str]:
    """Validate decoded extension comparator manifest JSON against expected canonical manifest."""
    if not isinstance(manifest, dict):
        return [f"{manifest_rel}:1: manifest root must be a JSON object"]

    errors: list[str] = []
    missing_keys = [k for k in EXTENSION_REQUIRED_TOP_KEYS if k not in manifest]
    if missing_keys:
        errors.append(f"{manifest_rel}:1: missing required top-level key(s): {missing_keys}")
    extra_keys = sorted(set(manifest.keys()) - set(EXTENSION_REQUIRED_TOP_KEYS))
    if extra_keys:
        errors.append(f"{manifest_rel}:1: unexpected top-level key(s): {extra_keys}")

    if manifest.get("schema_version") != expected["schema_version"]:
        errors.append(
            f"{manifest_rel}:1: schema_version mismatch "
            f"(got {manifest.get('schema_version')!r}, expected {expected['schema_version']!r})"
        )
    if manifest.get("challenge_module") != expected["challenge_module"]:
        errors.append(
            f"{manifest_rel}:1: challenge_module mismatch "
            f"(got {manifest.get('challenge_module')!r}, expected {expected['challenge_module']!r})"
        )

    got_mods = manifest.get("solution_modules")
    if (
        not isinstance(got_mods, list)
        or not all(isinstance(m, str) and m for m in got_mods)
        or got_mods != expected["solution_modules"]
    ):
        errors.append(
            f"{manifest_rel}:1: solution_modules mismatch "
            f"(got {got_mods!r}, expected {expected['solution_modules']!r})"
        )

    allowed_axioms = manifest.get("allowed_axioms")
    if not isinstance(allowed_axioms, list) or len(allowed_axioms) != 0:
        errors.append(
            f"{manifest_rel}:1: allowed_axioms must be empty [] (strict zero-axiom), "
            f"got {allowed_axioms!r}"
        )

    got_toolchain = manifest.get("lean_toolchain")
    if not isinstance(got_toolchain, str) or not got_toolchain.strip():
        errors.append(
            f"{manifest_rel}:1: lean_toolchain must be a non-empty string, got {got_toolchain!r}"
        )
    elif expected["lean_toolchain"] and got_toolchain != expected["lean_toolchain"]:
        errors.append(
            f"{manifest_rel}:1: lean_toolchain mismatch "
            f"(got {got_toolchain!r}, expected {expected['lean_toolchain']!r})"
        )

    if manifest.get("contract_sha256") != expected["contract_sha256"]:
        got_sha = manifest.get("contract_sha256")
        exp_sha = expected["contract_sha256"]
        got_disp = got_sha[:16] + "..." if isinstance(got_sha, str) else repr(got_sha)
        errors.append(
            f"{manifest_rel}:1: contract_sha256 drift "
            f"(got {got_disp}, expected {exp_sha[:16]}...)"
        )

    raw_theorems = manifest.get("theorems")
    exp_theorems: list[dict[str, str]] = expected["theorems"]
    if not isinstance(raw_theorems, list):
        errors.append(f"{manifest_rel}:1: 'theorems' must be a JSON array")
        return errors

    if len(raw_theorems) != len(exp_theorems):
        errors.append(
            f"{manifest_rel}:1: theorem count mismatch "
            f"(got {len(raw_theorems)}, expected {len(exp_theorems)})"
        )

    seen_challenges: dict[str, dict[str, str]] = {}
    seen_targets: set[str] = set()
    actual_order: list[str] = []
    structural_ok = True

    for idx, entry in enumerate(raw_theorems):
        if not isinstance(entry, dict):
            errors.append(f"{manifest_rel}:1: theorems[{idx}] must be a JSON object")
            structural_ok = False
            continue
        missing_e = [k for k in EXTENSION_REQUIRED_THEOREM_KEYS if k not in entry]
        extra_e = sorted(set(entry.keys()) - set(EXTENSION_REQUIRED_THEOREM_KEYS))
        if missing_e:
            errors.append(f"{manifest_rel}:1: theorems[{idx}] missing key(s): {missing_e}")
            structural_ok = False
            continue
        if extra_e:
            errors.append(f"{manifest_rel}:1: theorems[{idx}] unexpected key(s): {extra_e}")
            structural_ok = False
        if not all(
            isinstance(entry[k], str) and entry[k] for k in EXTENSION_REQUIRED_THEOREM_KEYS
        ):
            errors.append(
                f"{manifest_rel}:1: theorems[{idx}] fields {list(EXTENSION_REQUIRED_THEOREM_KEYS)} "
                "must be non-empty strings"
            )
            structural_ok = False
            continue
        c_decl = entry["challenge_decl"]
        t_decl = entry["target_decl"]
        if c_decl in seen_challenges:
            errors.append(f"{manifest_rel}:1: duplicate challenge_decl '{c_decl}'")
            structural_ok = False
            continue
        if t_decl in seen_targets:
            errors.append(f"{manifest_rel}:1: duplicate target_decl '{t_decl}'")
            structural_ok = False
        seen_challenges[c_decl] = entry
        seen_targets.add(t_decl)
        actual_order.append(c_decl)

    exp_by_challenge = {e["challenge_decl"]: e for e in exp_theorems}
    exp_order = [e["challenge_decl"] for e in exp_theorems]

    for exp_entry in exp_theorems:
        c_decl = exp_entry["challenge_decl"]
        if c_decl not in seen_challenges:
            errors.append(
                f"{manifest_rel}:1: missing theorem entry '{c_decl}' -> '{exp_entry['target_decl']}'"
            )
            continue
        got_entry = seen_challenges[c_decl]
        if got_entry["target_decl"] != exp_entry["target_decl"]:
            errors.append(
                f"{manifest_rel}:1: theorem '{c_decl}' target_decl mismatch "
                f"(got {got_entry['target_decl']!r}, expected {exp_entry['target_decl']!r})"
            )
        if got_entry["target_module"] != exp_entry["target_module"]:
            errors.append(
                f"{manifest_rel}:1: theorem '{c_decl}' target_module mismatch "
                f"(got {got_entry['target_module']!r}, expected {exp_entry['target_module']!r})"
            )
        if got_entry["signature_sha256"] != exp_entry["signature_sha256"]:
            errors.append(
                f"{manifest_rel}:1: theorem '{c_decl}' signature_sha256 drift "
                f"(got {got_entry['signature_sha256'][:16]}..., "
                f"expected {exp_entry['signature_sha256'][:16]}...)"
            )

    for c_decl in actual_order:
        if c_decl not in exp_by_challenge:
            errors.append(f"{manifest_rel}:1: unexpected theorem entry '{c_decl}'")

    if structural_ok and set(actual_order) == set(exp_order) and actual_order != exp_order:
        errors.append(
            f"{manifest_rel}:1: 'theorems' order does not match {csc.EXTENSION_CONTRACT_REL}"
        )

    return errors


def compute_expected_manifest(
    repo_root: Path,
    *,
    check_spine: bool = True,
) -> tuple[dict[str, Any] | None, list[str]]:
    """Validate structural/hygiene/target/policy/toolchain/namespace invariants and compute spine manifest."""
    errors: list[str] = []

    # 1. Verify layers.toml zero-axiom policy for Dao.Alignment.Spine.
    errors.extend(check_layers_policy(repo_root))

    # 2. Read lean-toolchain.
    toolchain, tc_errors = read_lean_toolchain(repo_root)
    errors.extend(tc_errors)

    # 3. Parse and validate SpineChallengeContract.lean (without checking stale JSON manifest).
    contract_path = repo_root / csc.CONTRACT_REL
    if not contract_path.is_file():
        errors.append(f"{csc.CONTRACT_REL}:1: missing challenge contract file")
        return None, _dedup_errors(errors)

    try:
        raw_bytes = contract_path.read_bytes()
        raw_text = raw_bytes.decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        errors.append(f"{csc.CONTRACT_REL}:1: failed to read UTF-8 contract file: {exc}")
        return None, _dedup_errors(errors)

    parsed, parse_errs = csc.parse_contract(raw_text, rel_path=csc.CONTRACT_REL)
    errors.extend(parse_errs)

    if check_spine:
        errors.extend(csc.check_spine_targets(repo_root / csc.SPINE_REL, parsed, csc.CONTRACT_REL))

    file_sha256 = csc.sha256_bytes(raw_bytes)
    utf8_sha256 = csc.sha256_bytes(raw_text.encode("utf-8"))
    if file_sha256 != utf8_sha256:
        errors.append(
            f"{csc.CONTRACT_REL}:1: raw byte SHA-256 ({file_sha256[:16]}...) differs from "
            f"UTF-8 decoded SHA-256 ({utf8_sha256[:16]}...)"
        )

    scrubbed_lines = {
        " ".join(line.strip().split())
        for line in csc.scrub_lean_comments_and_strings(raw_text).splitlines()
    }
    if f"namespace {CHALLENGE_MODULE}" not in scrubbed_lines:
        errors.append(
            f"{csc.CONTRACT_REL}:1: expected 'namespace {CHALLENGE_MODULE}' declaration"
        )
    if f"end {CHALLENGE_MODULE}" not in scrubbed_lines:
        errors.append(
            f"{csc.CONTRACT_REL}:1: expected 'end {CHALLENGE_MODULE}' declaration"
        )

    expected: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "challenge_module": CHALLENGE_MODULE,
        "solution_module": SOLUTION_MODULE,
        "allowed_axioms": [],
        "lean_toolchain": toolchain if toolchain is not None else "",
        "contract_sha256": file_sha256,
        "theorems": _build_theorems_list(parsed),
    }
    return expected, _dedup_errors(errors)


def render_manifest_json(manifest: dict[str, Any]) -> str:
    return json.dumps(manifest, indent=2, ensure_ascii=False) + "\n"


def validate_manifest_data(
    manifest: Any,
    expected: dict[str, Any],
    *,
    manifest_rel: str = MANIFEST_REL,
) -> list[str]:
    """Validate decoded manifest JSON against the expected canonical manifest."""
    if not isinstance(manifest, dict):
        return [f"{manifest_rel}:1: manifest root must be a JSON object"]

    errors: list[str] = []

    missing_keys = [k for k in REQUIRED_TOP_KEYS if k not in manifest]
    if missing_keys:
        errors.append(f"{manifest_rel}:1: missing required top-level key(s): {missing_keys}")
    extra_keys = sorted(set(manifest.keys()) - set(REQUIRED_TOP_KEYS))
    if extra_keys:
        errors.append(f"{manifest_rel}:1: unexpected top-level key(s): {extra_keys}")

    if manifest.get("schema_version") != expected["schema_version"]:
        errors.append(
            f"{manifest_rel}:1: schema_version mismatch "
            f"(got {manifest.get('schema_version')!r}, expected {expected['schema_version']!r})"
        )

    if manifest.get("challenge_module") != expected["challenge_module"]:
        errors.append(
            f"{manifest_rel}:1: challenge_module mismatch "
            f"(got {manifest.get('challenge_module')!r}, expected {expected['challenge_module']!r})"
        )

    if manifest.get("solution_module") != expected["solution_module"]:
        errors.append(
            f"{manifest_rel}:1: solution_module mismatch "
            f"(got {manifest.get('solution_module')!r}, expected {expected['solution_module']!r})"
        )

    allowed_axioms = manifest.get("allowed_axioms")
    if not isinstance(allowed_axioms, list) or len(allowed_axioms) != 0:
        errors.append(
            f"{manifest_rel}:1: allowed_axioms must be empty [] (strict zero-axiom), "
            f"got {allowed_axioms!r}"
        )

    got_toolchain = manifest.get("lean_toolchain")
    if not isinstance(got_toolchain, str) or not got_toolchain.strip():
        errors.append(
            f"{manifest_rel}:1: lean_toolchain must be a non-empty string, got {got_toolchain!r}"
        )
    elif expected["lean_toolchain"] and got_toolchain != expected["lean_toolchain"]:
        errors.append(
            f"{manifest_rel}:1: lean_toolchain mismatch "
            f"(got {got_toolchain!r}, expected {expected['lean_toolchain']!r})"
        )

    if manifest.get("contract_sha256") != expected["contract_sha256"]:
        got_sha = manifest.get("contract_sha256")
        exp_sha = expected["contract_sha256"]
        got_disp = got_sha[:16] + "..." if isinstance(got_sha, str) else repr(got_sha)
        errors.append(
            f"{manifest_rel}:1: contract_sha256 drift "
            f"(got {got_disp}, expected {exp_sha[:16]}...)"
        )

    raw_theorems = manifest.get("theorems")
    exp_theorems: list[dict[str, str]] = expected["theorems"]
    if not isinstance(raw_theorems, list):
        errors.append(f"{manifest_rel}:1: 'theorems' must be a JSON array")
        return errors

    if len(raw_theorems) != len(exp_theorems):
        errors.append(
            f"{manifest_rel}:1: theorem count mismatch "
            f"(got {len(raw_theorems)}, expected {len(exp_theorems)})"
        )

    seen_challenges: dict[str, dict[str, str]] = {}
    seen_targets: set[str] = set()
    actual_order: list[str] = []
    structural_ok = True

    for idx, entry in enumerate(raw_theorems):
        if not isinstance(entry, dict):
            errors.append(f"{manifest_rel}:1: theorems[{idx}] must be a JSON object")
            structural_ok = False
            continue
        missing_e = [k for k in REQUIRED_THEOREM_KEYS if k not in entry]
        extra_e = sorted(set(entry.keys()) - set(REQUIRED_THEOREM_KEYS))
        if missing_e:
            errors.append(f"{manifest_rel}:1: theorems[{idx}] missing key(s): {missing_e}")
            structural_ok = False
            continue
        if extra_e:
            errors.append(f"{manifest_rel}:1: theorems[{idx}] unexpected key(s): {extra_e}")
            structural_ok = False
        if not all(isinstance(entry[k], str) and entry[k] for k in REQUIRED_THEOREM_KEYS):
            errors.append(
                f"{manifest_rel}:1: theorems[{idx}] fields {list(REQUIRED_THEOREM_KEYS)} "
                "must be non-empty strings"
            )
            structural_ok = False
            continue
        c_decl = entry["challenge_decl"]
        t_decl = entry["target_decl"]
        if c_decl in seen_challenges:
            errors.append(f"{manifest_rel}:1: duplicate challenge_decl '{c_decl}'")
            structural_ok = False
            continue
        if t_decl in seen_targets:
            errors.append(f"{manifest_rel}:1: duplicate target_decl '{t_decl}'")
            structural_ok = False
        seen_challenges[c_decl] = entry
        seen_targets.add(t_decl)
        actual_order.append(c_decl)

    exp_by_challenge = {e["challenge_decl"]: e for e in exp_theorems}
    exp_order = [e["challenge_decl"] for e in exp_theorems]

    for exp_entry in exp_theorems:
        c_decl = exp_entry["challenge_decl"]
        if c_decl not in seen_challenges:
            errors.append(
                f"{manifest_rel}:1: missing theorem entry '{c_decl}' -> '{exp_entry['target_decl']}'"
            )
            continue
        got_entry = seen_challenges[c_decl]
        if got_entry["target_decl"] != exp_entry["target_decl"]:
            errors.append(
                f"{manifest_rel}:1: theorem '{c_decl}' target_decl mismatch "
                f"(got {got_entry['target_decl']!r}, expected {exp_entry['target_decl']!r})"
            )
        if got_entry["signature_sha256"] != exp_entry["signature_sha256"]:
            errors.append(
                f"{manifest_rel}:1: theorem '{c_decl}' signature_sha256 drift "
                f"(got {got_entry['signature_sha256'][:16]}..., "
                f"expected {exp_entry['signature_sha256'][:16]}...)"
            )

    for c_decl in actual_order:
        if c_decl not in exp_by_challenge:
            errors.append(f"{manifest_rel}:1: unexpected theorem entry '{c_decl}'")

    if structural_ok and set(actual_order) == set(exp_order) and actual_order != exp_order:
        errors.append(
            f"{manifest_rel}:1: 'theorems' order does not match {csc.CONTRACT_REL}"
        )

    return errors


def _reject_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def audit_repo(
    repo_root: Path,
    *,
    manifest_path: Path | None = None,
    check_spine: bool = True,
) -> tuple[list[str], dict[str, Any] | None]:
    """Run all comparator-readiness checks on `repo_root`."""
    expected, errors = compute_expected_manifest(repo_root, check_spine=check_spine)
    default_manifest = repo_root / MANIFEST_REL
    target_manifest = manifest_path if manifest_path is not None else default_manifest
    manifest_rel = _display_rel(target_manifest, repo_root, MANIFEST_REL)

    if not target_manifest.is_file():
        errors.append(f"{manifest_rel}:1: missing comparator manifest file (run --write-manifest)")
        return _dedup_errors(errors), expected

    try:
        loaded = json.loads(
            target_manifest.read_text(encoding="utf-8"),
            object_pairs_hook=_reject_duplicate_json_keys,
        )
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        errors.append(f"{manifest_rel}:1: invalid JSON manifest: {exc}")
        return _dedup_errors(errors), expected

    if (repo_root / csc.CONTRACT_REL).is_file():
        if target_manifest.resolve() == default_manifest.resolve():
            errors.extend(csc.check_repo(repo_root, check_spine=check_spine))
        else:
            pin, load_errs = csc.load_comparator_manifest(
                target_manifest.parent,
                target_manifest.name,
                contract_rel=csc.CONTRACT_REL,
            )
            if load_errs or pin is None:
                errors.extend(load_errs)
            else:
                errors.extend(
                    csc.check_repo(repo_root, manifest=pin, check_spine=check_spine)
                )

    if expected is not None:
        errors.extend(validate_manifest_data(loaded, expected, manifest_rel=manifest_rel))

    return _dedup_errors(errors), expected


def write_manifest(
    repo_root: Path,
    *,
    manifest_path: Path | None = None,
    check_spine: bool = True,
) -> tuple[list[str], dict[str, Any] | None]:
    """Deterministically regenerate `spine_comparator_manifest.json` after structural/policy checks."""
    expected, errors = compute_expected_manifest(repo_root, check_spine=check_spine)
    if errors or expected is None:
        return errors, None

    target_manifest = manifest_path if manifest_path is not None else (repo_root / MANIFEST_REL)
    target_manifest.parent.mkdir(parents=True, exist_ok=True)
    target_manifest.write_text(render_manifest_json(expected), encoding="utf-8", newline="\n")
    return [], expected


def audit_extension_repo(
    repo_root: Path,
    *,
    contract_path: Path | None = None,
    manifest_path: Path | None = None,
    check_targets: bool = True,
) -> tuple[list[str], dict[str, Any] | None]:
    """Run all comparator-readiness checks on the extension contract and manifest."""
    expected, errors = compute_expected_extension_manifest(
        repo_root,
        contract_path=contract_path,
        check_targets=check_targets,
    )
    default_manifest = repo_root / EXTENSION_MANIFEST_REL
    target_manifest = manifest_path if manifest_path is not None else default_manifest
    manifest_rel = _display_rel(target_manifest, repo_root, EXTENSION_MANIFEST_REL)
    target_contract = (
        contract_path if contract_path is not None else (repo_root / csc.EXTENSION_CONTRACT_REL)
    )
    rel_contract = _display_rel(target_contract, repo_root, csc.EXTENSION_CONTRACT_REL)

    if not target_manifest.is_file():
        errors.append(
            f"{manifest_rel}:1: missing extension comparator manifest file (run --write-manifest)"
        )
        return _dedup_errors(errors), expected

    try:
        loaded = json.loads(
            target_manifest.read_text(encoding="utf-8"),
            object_pairs_hook=_reject_duplicate_json_keys,
        )
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        errors.append(f"{manifest_rel}:1: invalid JSON manifest: {exc}")
        return _dedup_errors(errors), expected

    if target_contract.is_file():
        if target_manifest.resolve() == default_manifest.resolve():
            errors.extend(
                csc.check_extension_repo(
                    repo_root,
                    contract_path=target_contract,
                    check_targets=check_targets,
                )
            )
        else:
            pin, load_errs = csc.load_comparator_manifest(
                target_manifest.parent,
                target_manifest.name,
                contract_rel=rel_contract,
            )
            if load_errs or pin is None:
                errors.extend(load_errs)
            else:
                errors.extend(
                    csc.check_extension_repo(
                        repo_root,
                        contract_path=target_contract,
                        manifest=pin,
                        check_targets=check_targets,
                    )
                )

    if expected is not None:
        errors.extend(validate_extension_manifest_data(loaded, expected, manifest_rel=manifest_rel))

    return _dedup_errors(errors), expected


def write_extension_manifest(
    repo_root: Path,
    *,
    contract_path: Path | None = None,
    manifest_path: Path | None = None,
    check_targets: bool = True,
) -> tuple[list[str], dict[str, Any] | None]:
    """Deterministically regenerate `extension_comparator_manifest.json` after structural/policy checks."""
    expected, errors = compute_expected_extension_manifest(
        repo_root,
        contract_path=contract_path,
        check_targets=check_targets,
    )
    if errors or expected is None:
        return errors, None

    target_manifest = (
        manifest_path if manifest_path is not None else (repo_root / EXTENSION_MANIFEST_REL)
    )
    target_manifest.parent.mkdir(parents=True, exist_ok=True)
    target_manifest.write_text(render_manifest_json(expected), encoding="utf-8", newline="\n")
    return [], expected


def main(argv: list[str] | None = None) -> int:
    doc_first = __doc__.splitlines()[0] if __doc__ else ""
    parser = argparse.ArgumentParser(description=doc_first)
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="repository root directory",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        default=None,
        help=f"override spine manifest path (default: <root>/{MANIFEST_REL})",
    )
    parser.add_argument(
        "--extension-manifest",
        type=Path,
        default=None,
        help=f"override extension manifest path (default: <root>/{EXTENSION_MANIFEST_REL})",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="verify comparator manifest(s) and readiness invariants (default)",
    )
    mode.add_argument(
        "--write",
        "--write-manifest",
        dest="write",
        action="store_true",
        help="deterministically regenerate spine (and present extension) comparator manifest(s)",
    )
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
        "--require-extension",
        action="store_true",
        help="fail if formal/Dao/Test/ExtensionChallengeContract.lean is missing",
    )
    args = parser.parse_args(argv)

    repo_root = args.root.resolve()
    manifest_path = args.manifest.resolve() if args.manifest is not None else None
    ext_manifest_path = (
        args.extension_manifest.resolve() if args.extension_manifest is not None else None
    )
    display_manifest = _display_rel(
        manifest_path if manifest_path is not None else (repo_root / MANIFEST_REL),
        repo_root,
        MANIFEST_REL,
    )
    display_ext_manifest = _display_rel(
        ext_manifest_path if ext_manifest_path is not None else (repo_root / EXTENSION_MANIFEST_REL),
        repo_root,
        EXTENSION_MANIFEST_REL,
    )

    ext_contract_exists = (repo_root / csc.EXTENSION_CONTRACT_REL).is_file()
    ext_manifest_exists = (
        ext_manifest_path.is_file()
        if ext_manifest_path is not None
        else (repo_root / EXTENSION_MANIFEST_REL).is_file()
    )
    handle_extension = (
        args.require_extension
        or args.extension_manifest is not None
        or ext_contract_exists
        or ext_manifest_exists
    )

    if args.write:
        spine_errors, written = write_manifest(
            repo_root,
            manifest_path=manifest_path,
            check_spine=not args.skip_spine_check,
        )
        ext_errors: list[str] = []
        ext_written: dict[str, Any] | None = None
        if handle_extension:
            ext_errors, ext_written = write_extension_manifest(
                repo_root,
                manifest_path=ext_manifest_path,
                check_targets=not args.skip_target_check,
            )
        if spine_errors or written is None:
            for err in spine_errors:
                print(err, file=sys.stderr)
            print(f"FAIL: {display_manifest} ({len(spine_errors)} error(s))", file=sys.stderr)
        if handle_extension and (ext_errors or ext_written is None):
            for err in ext_errors:
                print(err, file=sys.stderr)
            print(f"FAIL: {display_ext_manifest} ({len(ext_errors)} error(s))", file=sys.stderr)
        if spine_errors or written is None or (handle_extension and (ext_errors or ext_written is None)):
            return 1
        print(
            f"PASS: wrote {display_manifest} "
            f"(schema={written['schema_version']}, "
            f"toolchain={written['lean_toolchain']}, "
            f"theorems={len(written['theorems'])}, "
            f"allowed_axioms=[], "
            f"contract_sha256={written['contract_sha256'][:16]}..., "
            f"layers_policy=zero_axiom)"
        )
        if handle_extension and ext_written is not None:
            print(
                f"PASS: wrote {display_ext_manifest} "
                f"(schema={ext_written['schema_version']}, "
                f"toolchain={ext_written['lean_toolchain']}, "
                f"modules={len(ext_written['solution_modules'])}, "
                f"theorems={len(ext_written['theorems'])}, "
                f"allowed_axioms=[], "
                f"contract_sha256={ext_written['contract_sha256'][:16]}..., "
                f"layers_policy=zero_axiom)"
            )
        return 0

    spine_errors, expected = audit_repo(
        repo_root,
        manifest_path=manifest_path,
        check_spine=not args.skip_spine_check,
    )
    ext_errors = []
    ext_expected: dict[str, Any] | None = None
    if handle_extension:
        ext_errors, ext_expected = audit_extension_repo(
            repo_root,
            manifest_path=ext_manifest_path,
            check_targets=not args.skip_target_check,
        )
    if spine_errors or expected is None:
        for err in spine_errors:
            print(err, file=sys.stderr)
        print(f"FAIL: {display_manifest} ({len(spine_errors)} error(s))", file=sys.stderr)
    if handle_extension and (ext_errors or ext_expected is None):
        for err in ext_errors:
            print(err, file=sys.stderr)
        print(f"FAIL: {display_ext_manifest} ({len(ext_errors)} error(s))", file=sys.stderr)
    if spine_errors or expected is None or (handle_extension and (ext_errors or ext_expected is None)):
        return 1

    print(
        f"PASS: {display_manifest} "
        f"(schema={expected['schema_version']}, "
        f"toolchain={expected['lean_toolchain']}, "
        f"theorems={len(expected['theorems'])}, "
        f"allowed_axioms=[], "
        f"contract_sha256={expected['contract_sha256'][:16]}..., "
        f"layers_policy=zero_axiom)"
    )
    if handle_extension and ext_expected is not None:
        print(
            f"PASS: {display_ext_manifest} "
            f"(schema={ext_expected['schema_version']}, "
            f"toolchain={ext_expected['lean_toolchain']}, "
            f"modules={len(ext_expected['solution_modules'])}, "
            f"theorems={len(ext_expected['theorems'])}, "
            f"allowed_axioms=[], "
            f"contract_sha256={ext_expected['contract_sha256'][:16]}..., "
            f"layers_policy=zero_axiom)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
