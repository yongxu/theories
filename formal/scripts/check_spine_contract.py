#!/usr/bin/env python3
"""Audit `formal/Dao/Test/SpineChallengeContract.lean` against silent statement drift.

Standalone Python 3 standard-library checker (safe under `python3 -B -O`, zero bare `assert`).
Verifies:
  1. Import hygiene (`Dao.Alignment.Spine` imported; zero `Mathlib`/`Lean`/quarantined imports).
  2. Zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`,
     `constant`, `partial`, `implemented_by`, `extern`, `deriving ... Repr`) on comment- and
     string-scrubbed Lean source.
  3. Declaration discipline: only `theorem challenge_<name> : <exact statement> := @Dao.Alignment.Spine.<name>`
     declarations are permitted (no pre-colon binders, no tactics/`by`, no helper defs/instances).
  4. Pinned SHA-256 manifest: every pinned `challenge_<name>` exists with its exact target and
     canonicalized signature SHA-256, and the contract file's SHA-256 matches the pinned digest.
  5. Cross-check that every pinned target theorem exists in `formal/Dao/Alignment/Spine.lean`.

Exits 0 on a clean contract, 1 with `file:line: <diagnostic>` lines on stderr otherwise.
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
    "Dao.Alignment.Theory.",
    "Dao.Alignment.Governance.",
    "Dao.Alignment.Runtime.",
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

# BEGIN PINNED_MANIFEST (regenerate via `python3 -B formal/scripts/check_spine_contract.py --print-manifest`)
PINNED_MANIFEST: dict[str, Any] = {
    "contract_rel": CONTRACT_REL,
    "file_sha256": "6875adcb78a7f31e31b6f0d6b5571288dbb66626f21ea1d822e56544208cf63b",
    "declarations": {
        "challenge_prefixSplitRefutesTimelyCorrection": {
            "target": "Dao.Alignment.Spine.prefixSplitRefutesTimelyCorrection",
            "signature_sha256": "ffe1a0f96ad0f1dde764bebff0b5791b379913e318359756f2c650755e88762e",
        },
        "challenge_causalLatencyForcesPrefixBlindness": {
            "target": "Dao.Alignment.Spine.causalLatencyForcesPrefixBlindness",
            "signature_sha256": "5a932d1f61f4edbd70a8e249a01090d2e5185b560394af170cbe27b709876d0a",
        },
        "challenge_releaseWindowVsObservationLag": {
            "target": "Dao.Alignment.Spine.releaseWindowVsObservationLag",
            "signature_sha256": "b22c9cc5e77bed991c260bfe8ecf0b854c954f1e22d0ce018e28a1e73ea10be2",
        },
        "challenge_lockInDichotomyOnSpine": {
            "target": "Dao.Alignment.Spine.lockInDichotomyOnSpine",
            "signature_sha256": "377de3150fb9a52ebb2f68f9113bf01957243001035e56b240fcfba36fff89ce",
        },
        "challenge_onlineDynamicEdfAndCommitmentTrapOnSpine": {
            "target": "Dao.Alignment.Spine.onlineDynamicEdfAndCommitmentTrapOnSpine",
            "signature_sha256": "08ea7547d6a184a951c72da14deb7281a774cd0320030b61ccb63c0f392fa653",
        },
        "challenge_openTimeVaryingNetFlowEdfAndExogenousOutflowWallOnSpine": {
            "target": "Dao.Alignment.Spine.openTimeVaryingNetFlowEdfAndExogenousOutflowWallOnSpine",
            "signature_sha256": "ad71890a6972eda33f25541bb988121dbbef0924d9614cc8a76d7afe9e3ac23a",
        },
        "challenge_sybilImmuneBrakeAndGriefingWallOnSpine": {
            "target": "Dao.Alignment.Spine.sybilImmuneBrakeAndGriefingWallOnSpine",
            "signature_sha256": "1dc0758f84361b0bdb4780aee4bec3420930af018ed3e2018f02073a59b720f2",
        },
        "challenge_chronicDroughtTrilemmaOnSpine": {
            "target": "Dao.Alignment.Spine.chronicDroughtTrilemmaOnSpine",
            "signature_sha256": "7a8e7d5f093fe5cf5560b31c7dbc2a167f1a2aca5c1804267f40a7cdb5445d08",
        },
        "challenge_correlatedTriageAndHeterogeneousAuditorsOnSpine": {
            "target": "Dao.Alignment.Spine.correlatedTriageAndHeterogeneousAuditorsOnSpine",
            "signature_sha256": "5ab696dad02b3667abf9df5b1e32b47f587d0de439c4e1a0f6e489064fea21fa",
        },
        "challenge_hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine": {
            "target": "Dao.Alignment.Spine.hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine",
            "signature_sha256": "b61acc906c0087b5d7981886f665592bcfd84a9996484a2ed10a18efc1955c68",
        },
        "challenge_handoffGluingBridge": {
            "target": "Dao.Alignment.Spine.handoffGluingBridge",
            "signature_sha256": "f09ac830f298371d97efa3ffeaa1eaeaf5ac55ea09495ff5f0a368cdc5374643",
        },
        "challenge_acyclicJoinTreeGluesOnSpine": {
            "target": "Dao.Alignment.Spine.acyclicJoinTreeGluesOnSpine",
            "signature_sha256": "c7071ec6797428cab9997155ae7ccc5696a9e9f6abebe006b058c9841a70ed55",
        },
        "challenge_softCaptureIsPrefixSplitAndRequiresEscapeChannel": {
            "target": "Dao.Alignment.Spine.softCaptureIsPrefixSplitAndRequiresEscapeChannel",
            "signature_sha256": "7bb383ca81a4a9cbfc5e327c8f2736fbff999561e42247d32001020c49b3ebd2",
        },
        "challenge_sunsetBrakeReversibilityOnSpine": {
            "target": "Dao.Alignment.Spine.sunsetBrakeReversibilityOnSpine",
            "signature_sha256": "3de3011f612795b623382c1291e7236ab5879e9ab653000fd2a55de5219d843d",
        },
        "challenge_metaRevisionRequiresExternalDissentPort": {
            "target": "Dao.Alignment.Spine.metaRevisionRequiresExternalDissentPort",
            "signature_sha256": "3e5a2158f979b32798631e183c21c83d464f7d989b6510a0c8cfe8209cc77636",
        },
        "challenge_noEndogenousOriginOutsideSupportOnSpine": {
            "target": "Dao.Alignment.Spine.noEndogenousOriginOutsideSupportOnSpine",
            "signature_sha256": "921037216c98a600217393900e956b3cef985954c0c47d27fbe08515bc5b8e70",
        },
        "challenge_alignmentSpineNormativeBoundary": {
            "target": "Dao.Alignment.Spine.alignmentSpineNormativeBoundary",
            "signature_sha256": "abfecefd301821bcf9c6c74a80902f8fda31e2e633f5998202733ff64f726184",
        },
        "challenge_sixLayerDropPremiseSharpness": {
            "target": "Dao.Alignment.Spine.sixLayerDropPremiseSharpness",
            "signature_sha256": "5ead87de17da09fa3141f05b75d995c03838e99ab881e79b0ccb183a87383821",
        },
        "challenge_class7AsyncInterleavingAndFlpObstructionOnSpine": {
            "target": "Dao.Alignment.Spine.class7AsyncInterleavingAndFlpObstructionOnSpine",
            "signature_sha256": "e56707733769fa747da879b0d183345d15e9b1d99660e374af2e9ae8d9e59bf3",
        },
        "challenge_class8StrategicMultiAgentAndEscrowOnSpine": {
            "target": "Dao.Alignment.Spine.class8StrategicMultiAgentAndEscrowOnSpine",
            "signature_sha256": "857b115a3013061c85e2c2bbda57f62ba844a344ec10c9ef09d69d0045670c41",
        },
        "challenge_livenessSeparationAndFairRestorationOnSpine": {
            "target": "Dao.Alignment.Spine.livenessSeparationAndFairRestorationOnSpine",
            "signature_sha256": "375d2a8b9c8306e1a9ea056c41b7a44d8ad1d6d7914d07407fbe4f594c67137d",
        },
        "challenge_v5Class9LivenessAndSafetyOnSpine": {
            "target": "Dao.Alignment.Spine.v5Class9LivenessAndSafetyOnSpine",
            "signature_sha256": "4dfdc6347112724a75020032faea8d5012fe0bac1e8fe545c9c27ef6163dc3e8",
        },
    },
}
# END PINNED_MANIFEST


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonicalize_signature(sig: str) -> str:
    return re.sub(r"\s+", " ", sig.strip())


def signature_digest(sig: str) -> str:
    return sha256_bytes(canonicalize_signature(sig).encode("utf-8"))


def _is_allowed_import(mod: str) -> bool:
    if mod == "Dao.Alignment.Spine":
        return True
    if mod.startswith("Dao.Alignment.Quarantined"):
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

    # 2. Forbidden tokens and disallowed declaration keywords across scrubbed source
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

    # 3. Top-level structure & exact `theorem challenge_<name> : <sig> := @Dao.Alignment.Spine.<name>`
    blocks, bad_top, bad_opts = _split_top_level_theorem_blocks(scrubbed)
    for lineno, word in bad_top:
        errors.append(
            f"{rel_path}:{lineno}: disallowed top-level command '{word}' in challenge contract"
        )
    for lineno, opt in bad_opts:
        errors.append(
            f"{rel_path}:{lineno}: disallowed set_option '{opt}' in challenge contract"
        )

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
    manifest: dict[str, Any] = PINNED_MANIFEST,
    spine_path: Path | None = None,
) -> list[str]:
    parsed, errors = parse_contract(raw_text, rel_path=rel_path)

    expected_decls: dict[str, dict[str, str]] = manifest.get("declarations", {})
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
                "(update PINNED_MANIFEST via --print-manifest after review)"
            )

    expected_file_sha = manifest.get("file_sha256", "")
    actual_file_sha = sha256_bytes(raw_text.encode("utf-8"))
    if actual_file_sha != expected_file_sha:
        errors.append(
            f"{rel_path}:1: contract file SHA-256 drift "
            f"(got {actual_file_sha[:16]}..., pinned {expected_file_sha[:16]}...)"
        )

    if spine_path is not None:
        errors.extend(check_spine_targets(spine_path, parsed, rel_path))

    return errors


def check_repo(
    repo_root: Path,
    *,
    contract_path: Path | None = None,
    manifest: dict[str, Any] = PINNED_MANIFEST,
    check_spine: bool = True,
) -> list[str]:
    target_contract = contract_path if contract_path is not None else (repo_root / CONTRACT_REL)
    if not target_contract.is_file():
        return [f"{CONTRACT_REL}:1: missing challenge contract file"]
    try:
        rel_path = target_contract.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        rel_path = str(target_contract)
    raw_text = target_contract.read_text(encoding="utf-8")
    spine_path = (repo_root / SPINE_REL) if check_spine else None
    return check_contract_text(
        raw_text,
        rel_path=rel_path,
        manifest=manifest,
        spine_path=spine_path,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--contract", type=Path, default=None)
    parser.add_argument(
        "--skip-spine-check",
        action="store_true",
        help="skip cross-checking target theorem existence in formal/Dao/Alignment/Spine.lean",
    )
    parser.add_argument(
        "--print-manifest",
        action="store_true",
        help="print JSON manifest computed from the contract file and exit",
    )
    parser.add_argument("--quiet", action="store_true", help="suppress success summary on stdout")
    args = parser.parse_args(argv)

    repo_root = args.root.resolve()
    contract_path = args.contract.resolve() if args.contract is not None else (repo_root / CONTRACT_REL)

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

    errors = check_repo(
        repo_root,
        contract_path=contract_path,
        check_spine=not args.skip_spine_check,
    )
    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1
    if not args.quiet:
        count = len(PINNED_MANIFEST.get("declarations", {}))
        sha = PINNED_MANIFEST.get("file_sha256", "")[:16]
        print(f"OK: {CONTRACT_REL} ({count} pinned flagship spine bindings, sha256={sha}...)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
