#!/usr/bin/env python3
"""Independent -O-safe verifier for Paper 4 (Stopping Conflict From Within / 止戈, row PP2).

Two explicitly separated verification layers (stdlib-only, zero bare `assert`s):
- Layer A (Hard Formal, Receipt, SHA-256 & Provenance Checks):
  1. Strict JSON receipt schema validation across all 5 `main` receipts
     (`becoming` UTC `20261202T164633.825741Z`, `generative-viability`,
     `operational-space`, `constructive-synthesis`, AND promoted
     `overlapping-boundaries` `overlapping-boundaries-verification.json`, UTC
     `20261202T225647.975078Z`): `status == "passed"`, matching `toolchain`,
     matching `lean_version`, matching `mathlib_revision`/`mathlib_commit` (when
     Mathlib-dependent), matching non-empty `utc`, `kernel_checked == True`,
     `sorryAx == 0`, zero unapproved axioms (strictly subset of
     `{Classical.choice, Quot.sound, propext}`), and 100% SHA-256 coverage
     matching every `.lean` file in `modules` and `source_paths`.
  2. `OverlappingBoundaries` (`OB1 + OB2`) is promoted to `main` (`--root`, landed
     at `6f2db6b244`); `--ob-root` is retained as a deprecated optional override
     defaulting cleanly to `--root`, while still verifying all 6 historical `OB`
     commit SHAs (`e5f1ceb81f`, `7db3a63ef8`, `e6a0474998`, `86b06a1ce5`,
     `a6720a6eab`, `af789f03dd`) plus `landed_main` (`6f2db6b244`) on git.
  3. Verifies all `163` `main` entries (`61` `OverlappingBoundaries.*` + `102`
     inherited upstream decls) in CITATION-MANIFEST.json against BOTH their
     `.lean` source (exact line + exact kind) AND their JSON verification
     receipt (exact qualified ID, exact kind, and exact recorded transitive
     axiom profile).
  4. Scans all cited `.lean` files (plus `OverlappingBoundaries.lean`) for 0 uncommented
     occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
- Layer B (Prose Lint, Token Coverage, Audit Table & Firewall / Tier-3 Checks):
  5. Scans `paper4-stopping-conflict-from-within.md`, `README.md`, and
     `companion/REFEREE-GUIDE.md` (when present; `--require-paper` enforces paper4)
     for unregistered backticked Lean identifiers (expanding `Module.{a, b}` brace
     groups, checking PascalCase names, and disambiguating bare leaves via local context).
  6. Enforces a non-empty 4-column Premise-to-Claim Audit Table on `paper4`, plus
     strictly sentence/row-scoped checks for Firewall 1 (no live empirical IR / conflict
     dataset claim for `OB1+OB2`), Firewall 2 (`not_entails` / oversold L0 hygiene),
     Tier 3 *Zuozhuan* non-etymology rule, banned clichés, `x + f(x)` analogy-not-theorem
     rule, and quarantined symbols/exhibits.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True

APPROVED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})

FORBIDDEN_LEAN_TOKENS_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe)\b"
)

KNOWN_MODULES_AND_NAMESPACES = frozenset({
    "Becoming",
    "Becoming.Admission",
    "Becoming.Clearing",
    "Becoming.Continuation",
    "Becoming.DivisionAcrossConditions",
    "Becoming.EvaluativeIndependence",
    "Becoming.Exceeding",
    "Becoming.Flow",
    "Becoming.Frame",
    "Becoming.HandoffOptionEntry",
    "Becoming.Kernel",
    "Becoming.Kernel.Modal",
    "Becoming.OpenComposition",
    "Becoming.PacedStock",
    "Becoming.ParamIndependent",
    "Becoming.RelativePosition",
    "Becoming.Retaining",
    "Becoming.RuleCapture",
    "Becoming.SharedCodes",
    "Becoming.Significance",
    "Becoming.Viability",
    "Becoming.Web",
    "Generative",
    "GenerativeCore",
    "GenerativeViability",
    "GenerativeViability.Core",
    "GenerativeViability.HoldBeforeSteering",
    "GenerativeViability.NonPossessiveSupport",
    "OperationalSpace",
    "OperationalSpace.Willems",
    "OperationalSpace.WillemsDissipative",
    "ConstructiveSynthesis",
    "ConstructiveSynthesis.APS",
    "ConstructiveSynthesis.APSSelfGeneration",
    "ConstructiveSynthesis.ReflectiveCapture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "OverlappingBoundaries",
    "OverlappingBoundaries.Core",
    "OverlappingBoundaries.DynamicsAndRegimes",
    "OverlappingBoundaries.StoppingConflictCore",
    "OverlappingBoundaries.StoppingConflictDynamics",
    # Short module / namespace names
    "APS",
    "APSSelfGeneration",
    "Clearing",
    "Closed",
    "Core",
    "DivisionAcrossConditions",
    "DynamicsAndRegimes",
    "EvaluativeIndependence",
    "Exceeding",
    "Flow",
    "HandoffOptionEntry",
    "HoldBeforeSteering",
    "Kernel.Modal",
    "Modal",
    "NonPossessiveSupport",
    "OpenComposition",
    "PacedStock",
    "ParamIndep",
    "PremiseRecognition",
    "ReflectiveCapture",
    "ReflectiveCaptureAndOpenFuture",
    "RelativePosition",
    "RuleCapture",
    "SharedCodes",
    "StoppingConflict",
    "StoppingConflictCore",
    "StoppingConflictDynamics",
    "Viability",
    "Willems",
    "WillemsDissipative",
})

BENIGN_BACKTICK_TOKENS = frozenset({
    # Lean 4 / Mathlib built-ins, axioms, tactics, stdlib
    "Classical.choice",
    "Classical.choose",
    "Quot.sound",
    "propext",
    "Iff.rfl",
    "rfl",
    "trivial",
    "native_decide",
    "sorryAx",
    "BoundarySystem.mk.injEq",
    "OverlappingBoundaries.BoundarySystem.mk.injEq",
    "Init",
    "Lean",
    "Mathlib",
    "Nat",
    "Prop",
    "Bool",
    "Real",
    "Unit",
    "Sum",
    "Sum.inr",
    "Option",
    "Finset",
    "Fintype",
    "Decidable",
    "Nonempty",
    "True",
    "False",
    "List.Nodup",
    "Nodup",
    "OrderHom.gfp",
    # Abstract theorem parameters & local names from OB1+OB2 signatures
    "AgreeCoarse",
    "AgreeWide",
    "IsDefensive",
    "Posture",
    "ExtHide",
    "ExtKeep",
    "ObsOuter",
    "Obs",
    "Dist",
    "Int",
    "Target",
    "pDef",
    "pAtk",
    "hRefines",
    "hMerged",
    "hDef",
    "hNotDef",
    "hWideClosed",
    "hFloor",
    "hLag",
    "hHoldLt",
    "hSafe",
    "hOpen",
    "hRevocable",
    "hInit",
    "hInitA",
    "hInitB",
    "hSoloA",
    "hDefB",
    "hSoloShort",
    "hCoalitionCovers",
    "hNarrowRival",
    "hA_fits",
    "hTotal_fits",
    "hEffPos",
    "hNarrowFail",
    "hWidePass",
    "hFloorPos",
    "hPredOver",
    "hOutlay",
    "hNoRet",
    "hMedRet",
    "hL",
    "hR",
    "tol_lifts",
    "G_hide_rises",
    "wire_outer_warn",
    "wire_hide_warn",
    "hide_post_viable",
    "hide_post_budget",
    "hide_warn_margin",
    "hide_init_margin",
    "x_crit_hide",
    "warnHide",
    "H_safe_hide",
    "resCrit",
    "isVuln",
    "_disjointPerceived",
    "fightBurden",
    "specNarrow",
    "specWide",
    "c_ret",
    "W_zhige",
    "prodOnt",
    "xorPartnerA",
    "xorPartnerB",
    "dHold",
    "dFast",
    "dSafe",
    "renewSafe",
    "dGate",
    "dBase",
    "dPred",
    "cPred",
    "renewA",
    "drawA",
    "renewB",
    "drawB",
    "floorA",
    "floorB",
    "resA0",
    "resB0",
    # Record fields, projections, & constructor labels
    "A.perceived",
    "A.sustenance",
    "B.perceived",
    "B.sustenance",
    "L.given",
    "L.taken",
    "L.present",
    "W.level",
    "W.active",
    "W.Dependent",
    "P.g",
    "P.bound",
    "fp.floor",
    "fp.lag",
    "fp.dHold",
    "fp.dFast",
    "fp.dSafe",
    "fp.renewSafe",
    "fp.dGate",
    "st.res",
    "c.tol",
    "c.warnObs",
    "c.maxLag",
    "c.eta",
    "Clearing.clearer",
    "Clearing.web.active",
    "Clearing.web.Supported",
    "Clearing.web.requires",
    "Clearing.web.Retains",
    "Clearing.web.Adds",
    "Flow.Exceeding",
    "Exceeding.own_not_joint",
    "Exceeding.all_end",
    "Sharing",
    # Receipt schema keys & CLI / literature labels
    "lean_version",
    "mathlib_revision",
    "mathlib_commit",
    "source_paths",
    "source_sha256",
    "compile_order",
    "source_commit.main",
    "not_audited_by_name",
    "kernel_checked",
    "python_optimize",
    "source_unchanged_during_check",
    "sorry_ax_count",
    "axiom_dependencies",
    "environment_audit",
    "compiler_inj_eq_propext",
    "all_axioms_used",
    "lean_anchors",
    "quarantined_items",
    "lean_theorems",
    "main_receipts",
    "ob_receipts",
    "ob_provenance",
    "ob_train_wiring",
    "ob_train_audited",
    "ob_train_cleanup",
    "ob_train_head",
    "landed_main_commit",
    "check_overlapping_boundaries.py",
    "verify_paper4_claims.py",
    "TFT",
})

_NON_BOUNDARY_ABBREV_RE = re.compile(
    r"(?:et\s+al|e\.g|i\.e|vs|Fig|Eq|Sec|Thm|Def|Prop|cf|approx|Ch|No|Dr|Prof|St|p|pp|vol|no)\.$",
    re.IGNORECASE,
)


class SourceReader:
    """Read files directly from a workspace root."""

    def __init__(self, root: Path) -> None:
        self.root = root

    def exists(self, rel_path: str) -> bool:
        return (self.root / rel_path).is_file()

    def read_bytes(self, rel_path: str) -> bytes | None:
        p = self.root / rel_path
        if not p.is_file():
            return None
        return p.read_bytes()

    def read_text(self, rel_path: str) -> str | None:
        raw = self.read_bytes(rel_path)
        return raw.decode("utf-8") if raw is not None else None

    def batch_sha256(self, rel_paths: list[str]) -> dict[str, str | None]:
        out: dict[str, str | None] = {}
        for rp in rel_paths:
            p = self.root / rp
            out[rp] = hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None
        return out


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove `--` comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _extract_receipt_decl_map(
    data: dict,
    rrel: str,
    label: str,
    errors: list[str],
) -> tuple[dict[str, tuple[str, list[str]]] | None, int]:
    """Validate receipt declaration/axiom structure, 0 sorryAx, and approved axioms only."""
    modules = data.get("modules")
    if not isinstance(modules, list) or not modules:
        errors.append(f"[{label}] Receipt {rrel} missing non-empty 'modules' list")
        return None, 0

    decl_map: dict[str, tuple[str, list[str]]] = {}
    sorry_hits = 0
    unapproved_axioms: set[str] = set()
    total_ax_records = 0

    raw_sorry_count = data.get("sorry_ax_count")
    if raw_sorry_count is not None and raw_sorry_count != 0:
        sorry_hits += int(raw_sorry_count) if isinstance(raw_sorry_count, int) else 1

    for ax in data.get("all_axioms_used", []):
        ax_s = str(ax)
        if "sorry" in ax_s.lower():
            sorry_hits += 1
        elif ax_s not in APPROVED_AXIOMS:
            unapproved_axioms.add(ax_s)

    for key in ("generated_axiom_dependencies", "bridge_generated_axiom_dependencies"):
        dep_map = data.get(key, {})
        if isinstance(dep_map, dict):
            for ax_list in dep_map.values():
                if isinstance(ax_list, list):
                    for ax in ax_list:
                        ax_s = str(ax)
                        if "sorry" in ax_s.lower():
                            sorry_hits += 1
                        elif ax_s not in APPROVED_AXIOMS:
                            unapproved_axioms.add(ax_s)

    env_audit = data.get("environment_audit")
    if isinstance(env_audit, dict):
        for mod_audit in env_audit.values():
            if isinstance(mod_audit, dict):
                for ax in mod_audit.get("axioms", []):
                    ax_s = str(ax)
                    if "sorry" in ax_s.lower():
                        sorry_hits += 1
                    elif ax_s not in APPROVED_AXIOMS:
                        unapproved_axioms.add(ax_s)

    for mod in modules:
        if not isinstance(mod, dict):
            errors.append(f"[{label}] Receipt {rrel} contains non-object module entry")
            return None, sorry_hits
        if mod.get("kernel_checked") is False:
            errors.append(
                f"[{label}] Receipt {rrel} reports kernel_checked=False for {mod.get('module')!r}"
            )
            return None, sorry_hits
        ax_deps = mod.get("axiom_dependencies", {})
        if isinstance(ax_deps, dict):
            for ax_list in ax_deps.values():
                total_ax_records += 1
                if isinstance(ax_list, list):
                    for ax in ax_list:
                        ax_s = str(ax)
                        if "sorry" in ax_s.lower():
                            sorry_hits += 1
                        elif ax_s not in APPROVED_AXIOMS:
                            unapproved_axioms.add(ax_s)
        for ax in mod.get("axioms", []):
            total_ax_records += 1
            ax_s = str(ax)
            if "sorry" in ax_s.lower():
                sorry_hits += 1
            elif ax_s not in APPROVED_AXIOMS:
                unapproved_axioms.add(ax_s)
        decls = mod.get("declarations")
        if isinstance(decls, list):
            for decl in decls:
                if not isinstance(decl, dict) or "name" not in decl or "kind" not in decl:
                    continue
                dname = decl["name"]
                dkind = decl["kind"]
                axs = decl.get("axioms")
                if axs is None and isinstance(ax_deps, dict):
                    axs = ax_deps.get(dname)
                if not isinstance(axs, list):
                    errors.append(
                        f"[{label}] Receipt {rrel} missing axiom list for declaration {dname!r}"
                    )
                    return None, sorry_hits
                total_ax_records += 1
                for ax in axs:
                    ax_s = str(ax)
                    if "sorry" in ax_s.lower():
                        sorry_hits += 1
                    elif ax_s not in APPROVED_AXIOMS:
                        unapproved_axioms.add(ax_s)
                decl_map[dname] = (str(dkind), sorted(str(a) for a in axs))

    if not decl_map or total_ax_records == 0:
        errors.append(
            f"[{label}] Receipt {rrel} lacks declaration/axiom records (empty receipt rejected)"
        )
        return None, sorry_hits

    if sorry_hits > 0:
        errors.append(f"[{label}] Receipt {rrel} reports {sorry_hits} sorry/sorryAx entries")
        return None, sorry_hits

    if unapproved_axioms:
        errors.append(
            f"[{label}] Receipt {rrel} contains unapproved axiom(s): {sorted(unapproved_axioms)}"
        )
        return None, sorry_hits

    return decl_map, 0


def verify_receipts(
    receipts: list[dict],
    reader: SourceReader,
    lean_subdir: str,
    expected_toolchain: str,
    expected_lean_version: str,
    expected_mathlib: str,
    label: str,
    errors: list[str],
    verify_sha: bool = True,
) -> tuple[int, dict[str, dict[str, tuple[str, list[str]]]]]:
    """Strictly verify receipt schema, lean_version, mathlib, 0 sorryAx, and SHA-256 coverage."""
    passed = 0
    receipt_decls: dict[str, dict[str, tuple[str, list[str]]]] = {}

    for rec in receipts:
        rrel = rec.get("receipt")
        if not rrel:
            errors.append(f"[{label}] Receipt entry {rec.get('id')!r} missing 'receipt' path")
            continue
        raw_text = reader.read_text(rrel)
        if raw_text is None:
            errors.append(f"[{label}] Missing receipt file: {reader.root / rrel}")
            continue
        try:
            data = json.loads(raw_text)
        except json.JSONDecodeError as exc:
            errors.append(f"[{label}] Corrupt JSON in receipt {rrel}: {exc}")
            continue
        if not isinstance(data, dict):
            errors.append(f"[{label}] Receipt {rrel} is not a JSON object")
            continue

        expected_status = rec.get("expected_status", "passed")
        if data.get("status") != expected_status:
            errors.append(
                f"[{label}] Receipt {rrel} has status={data.get('status')!r} "
                f"(expected {expected_status!r})"
            )
            continue

        tc = data.get("toolchain")
        if not isinstance(tc, str) or not tc.strip():
            errors.append(f"[{label}] Receipt {rrel} missing non-empty 'toolchain' field")
            continue
        if expected_toolchain and tc != expected_toolchain:
            errors.append(
                f"[{label}] Receipt {rrel} toolchain={tc!r} != manifest {expected_toolchain!r}"
            )
            continue

        lv = data.get("lean_version")
        if not isinstance(lv, str) or not lv.strip():
            errors.append(f"[{label}] Receipt {rrel} missing non-empty 'lean_version' field")
            continue
        if expected_lean_version and lv != expected_lean_version:
            errors.append(
                f"[{label}] Receipt {rrel} lean_version={lv!r} != manifest {expected_lean_version!r}"
            )
            continue

        if rec.get("require_mathlib", True):
            ml = data.get("mathlib_commit") or data.get("mathlib_revision")
            if not isinstance(ml, str) or not ml.strip():
                errors.append(
                    f"[{label}] Receipt {rrel} missing non-empty 'mathlib_commit'/'mathlib_revision'"
                )
                continue
            if expected_mathlib and ml != expected_mathlib:
                errors.append(
                    f"[{label}] Receipt {rrel} mathlib={ml!r} != manifest {expected_mathlib!r}"
                )
                continue

        utc = data.get("utc") or data.get("verified_at_utc") or data.get("checked_at_utc")
        if not isinstance(utc, str) or not utc.strip():
            errors.append(f"[{label}] Receipt {rrel} missing non-empty UTC timestamp")
            continue
        expected_utc = rec.get("utc")
        if expected_utc and utc != expected_utc:
            errors.append(
                f"[{label}] Receipt {rrel} utc={utc!r} != manifest {expected_utc!r}"
            )
            continue

        if data.get("source_unchanged_during_check") is False:
            errors.append(f"[{label}] Receipt {rrel} reports source_unchanged_during_check=False")
            continue

        not_audited = data.get("not_audited_by_name")
        if isinstance(not_audited, dict):
            if not_audited.get("private") or not_audited.get("unnamed_instance_lines"):
                errors.append(
                    f"[{label}] Receipt {rrel} has non-empty not_audited_by_name: {not_audited}"
                )
                continue

        decl_map, _ = _extract_receipt_decl_map(data, rrel, label, errors)
        if decl_map is None:
            continue

        sp = data.get("source_paths")
        sh = data.get("source_sha256")
        if not isinstance(sp, dict) or not sp:
            errors.append(f"[{label}] Receipt {rrel} missing non-empty 'source_paths' map")
            continue
        if not isinstance(sh, dict) or not sh:
            errors.append(f"[{label}] Receipt {rrel} missing non-empty 'source_sha256' map")
            continue

        missing_mod_paths = [
            m.get("module") for m in data["modules"]
            if isinstance(m, dict) and m.get("module") not in sp
        ]
        if missing_mod_paths:
            errors.append(
                f"[{label}] Receipt {rrel} missing source_paths entries for module(s): "
                f"{missing_mod_paths[:5]}"
            )
            continue

        missing_digests = [k for k in sp if k not in sh]
        if missing_digests:
            errors.append(
                f"[{label}] Receipt {rrel} missing source_sha256 entries for "
                f"{len(missing_digests)} source_paths key(s): {missing_digests[:5]}"
            )
            continue

        if verify_sha:
            rel_list = [f"{lean_subdir}/{rel_src}" for rel_src in sp.values()]
            digests = reader.batch_sha256(rel_list)
            sha_mismatches = 0
            for mod_name, rel_src in sp.items():
                full_rel = f"{lean_subdir}/{rel_src}"
                got = digests.get(full_rel)
                if got is None or got != sh[mod_name]:
                    sha_mismatches += 1
            if sha_mismatches > 0:
                errors.append(
                    f"[{label}] Receipt {rrel} has {sha_mismatches} source_sha256 "
                    "mismatch(es)/missing file(s)"
                )
                continue

        receipt_decls[rrel] = decl_map
        passed += 1

    return passed, receipt_decls


def verify_lean_entries(
    entries: list[dict],
    reader: SourceReader,
    label: str,
    errors: list[str],
    receipt_decls: dict[str, dict[str, tuple[str, list[str]]]],
    extra_scan_files: list[str] | None = None,
) -> tuple[int, int]:
    """Verify exact source decl (line + kind), 0 forbidden Lean tokens, and receipt ID/kind/axioms."""
    file_cache: dict[str, tuple[list[str], str]] = {}
    verified = 0
    checked_files: set[str] = set()

    def scan_file_tokens(rel_file: str, raw: str) -> None:
        if rel_file not in file_cache:
            stripped = strip_lean_comments_and_strings(raw)
            file_cache[rel_file] = (raw.splitlines(), stripped)
        if rel_file not in checked_files:
            checked_files.add(rel_file)
            _, stripped = file_cache[rel_file]
            m_bad = FORBIDDEN_LEAN_TOKENS_RE.search(stripped)
            if m_bad:
                line_no = stripped[: m_bad.start()].count("\n") + 1
                errors.append(
                    f"[{label}] Forbidden Lean token `{m_bad.group(1)}` in "
                    f"{rel_file}:{line_no}"
                )

    for rel_extra in (extra_scan_files or []):
        raw_extra = reader.read_text(rel_extra)
        if raw_extra is None:
            errors.append(f"[{label}] Missing Lean source file: {reader.root / rel_extra}")
        else:
            scan_file_tokens(rel_extra, raw_extra)

    for entry in entries:
        rel_file = entry["file"]
        raw = reader.read_text(rel_file)
        if raw is None:
            errors.append(
                f"[{label}] Missing Lean source file: {reader.root / rel_file} (for {entry['id']})"
            )
            continue
        scan_file_tokens(rel_file, raw)

        lines, _ = file_cache[rel_file]
        expected_kind = entry["kind"]
        parts = entry["id"].split(".")
        cand_names = [".".join(parts[i:]) for i in range(len(parts))]
        cand_alt = "|".join(re.escape(c) for c in cand_names)
        decl_pat = re.compile(
            r"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
            + re.escape(expected_kind)
            + r"\s+(?:_root_\.)?(?:"
            + cand_alt
            + r")(?=[\s:({\[⦃]|$)"
        )
        line_idx = int(entry.get("line", 0))
        line_ok = (
            1 <= line_idx <= len(lines)
            and bool(decl_pat.match(lines[line_idx - 1].strip()))
        )
        if not line_ok:
            found_lines = [
                idx for idx, ln in enumerate(lines, 1) if decl_pat.match(ln.strip())
            ]
            if not found_lines:
                errors.append(
                    f"[{label}] Declaration `{entry['id']}` ({expected_kind}) not found in {rel_file}"
                )
            else:
                errors.append(
                    f"[{label}] Line/kind mismatch for `{entry['id']}` ({expected_kind}) in "
                    f"{rel_file}: manifest line {line_idx}, actual line(s) {found_lines}"
                )
            continue

        rrel = entry.get("receipt")
        rmap = receipt_decls.get(rrel or "")
        if rmap is None:
            errors.append(
                f"[{label}] No verified receipt map loaded for `{entry['id']}` (receipt={rrel!r})"
            )
            continue
        if entry["id"] not in rmap:
            errors.append(
                f"[{label}] Qualified declaration ID `{entry['id']}` absent from receipt {rrel}"
            )
            continue
        r_kind, r_axioms = rmap[entry["id"]]
        if r_kind != expected_kind:
            errors.append(
                f"[{label}] Kind mismatch for `{entry['id']}`: manifest={expected_kind!r}, "
                f"receipt={r_kind!r}"
            )
            continue
        m_axioms = sorted(str(a) for a in entry.get("axiom_profile", []))
        if r_axioms != m_axioms:
            errors.append(
                f"[{label}] Axiom mismatch for `{entry['id']}`: manifest={m_axioms}, "
                f"receipt={r_axioms}"
            )
            continue

        verified += 1

    return verified, len(checked_files)


def resolve_ob_source(
    root: Path,
    explicit_ob_root: Path | None,
    lean_subdir: str,
    errors_a: list[str],
    notices: list[str] | None = None,
) -> tuple[Path | None, str]:
    """Resolve OverlappingBoundaries source: defaults cleanly to `--root` (`main`); `--ob-root` is deprecated."""
    ob_receipt_rel = f"{lean_subdir}/overlapping-boundaries/overlapping-boundaries-verification.json"

    if explicit_ob_root is not None:
        if notices is not None:
            notices.append(
                "DEPRECATED: --ob-root is deprecated now that OverlappingBoundaries has landed on main; "
                "defaulting to --root is preferred."
            )
        ob_dir = explicit_ob_root.resolve()
        if not ob_dir.is_dir():
            errors_a.append(f"[OB] Explicit --ob-root does not exist: {ob_dir}")
            return None, "FAILED (missing --ob-root)"
        if not (ob_dir / ob_receipt_rel).is_file():
            errors_a.append(f"[OB] Receipt not found under --ob-root: {ob_dir / ob_receipt_rel}")
            return None, "FAILED (missing OB receipt)"
        return ob_dir, f"explicit --ob-root ({ob_dir})"

    if (root / ob_receipt_rel).is_file():
        return root, "LANDED ON MAIN (--root)"

    errors_a.append(
        "[OB] Could not find OverlappingBoundaries receipt on --root (`main`); "
        "ensure main includes OB-TRAIN (6f2db6b244) or pass deprecated --ob-root <path>"
    )
    return None, "FAILED (OB main receipt absent)"


def check_ob_git_provenance(
    ob_dir: Path,
    commits: dict,
    errors_a: list[str],
    skip_git: bool = False,
) -> str:
    """Verify OB1/OB2/OB-TRAIN commit hashes exist when inspecting a git repository."""
    if skip_git:
        return "git provenance skipped (--skip-git)"
    if not (ob_dir / ".git").exists():
        errors_a.append(f"[OB] Expected git repository at {ob_dir} to verify commit provenance")
        return "FAILED (non-git directory)"
    found: list[str] = []
    missing: list[str] = []
    for key, sha in commits.items():
        if not sha:
            continue
        proc = subprocess.run(
            ["git", "-C", str(ob_dir), "rev-parse", "--verify", f"{sha}^{{commit}}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc.returncode == 0:
            found.append(f"{key}={sha[:10]}")
        else:
            missing.append(f"{key}={sha[:10]}")
    if missing:
        errors_a.append(
            f"[OB] Missing/invalid OB git commit(s) in {ob_dir}: {', '.join(missing)}"
        )
        return f"FAILED ({', '.join(missing)})"
    return f"git commits verified ({', '.join(found)})"


def _parse_markdown_tables(text: str) -> list[tuple[list[str], list[tuple[int, list[str]]]]]:
    """Parse markdown tables into (header_cols, [(line_no, row_cols), ...])."""
    tables: list[tuple[list[str], list[tuple[int, list[str]]]]] = []
    lines = text.splitlines()
    i = 0
    while i + 1 < len(lines):
        hdr = lines[i].strip()
        sep = lines[i + 1].strip()
        if hdr.startswith("|") and hdr.endswith("|") and sep.startswith("|") and sep.endswith("|"):
            hdr_cols = [c.strip() for c in hdr.strip("|").split("|")]
            sep_cols = [c.strip() for c in sep.strip("|").split("|")]
            if (
                len(hdr_cols) >= 3
                and len(sep_cols) == len(hdr_cols)
                and all(re.fullmatch(r":?-{2,}:?", c) for c in sep_cols)
            ):
                rows: list[tuple[int, list[str]]] = []
                j = i + 2
                while j < len(lines):
                    rline = lines[j].strip()
                    if not (rline.startswith("|") and rline.endswith("|")):
                        break
                    rcols = [c.strip() for c in rline.strip("|").split("|")]
                    if len(rcols) == len(hdr_cols):
                        rows.append((j + 1, rcols))
                    j += 1
                tables.append((hdr_cols, rows))
                i = j
                continue
        i += 1
    return tables


def _resolve_table_ids_and_lines(
    id_cell: str,
    file_line_cell: str,
    manifest: dict,
    by_id: dict[str, dict],
) -> tuple[list[str], list[str]]:
    """Validate `(Qualified ID, File & Line)` cell pair against CITATION-MANIFEST.json."""
    errs: list[str] = []
    matched_ids: list[str] = []
    raw_ids = [t.strip() for t in re.findall(r"`([^`]+)`", id_cell) if t.strip()]
    if not raw_ids:
        errs.append(f"No backticked Lean identifier in cell {id_cell!r}")
        return matched_ids, errs

    # Expand `/`-paired suffixes such as `Becoming.OpenComposition.InterfaceContract` / `.hide`
    # or `GenerativeViability.SharedPoolProcess` / `sharedOrbitUncond`
    resolved_ids: list[str] = []
    first_id = raw_ids[0]
    first_prefix = first_id.rsplit(".", 1)[0] if "." in first_id else ""
    for idx, tok in enumerate(raw_ids):
        if idx == 0:
            resolved_ids.append(tok)
        elif tok.startswith(".") and first_id:
            resolved_ids.append(f"{first_id}{tok}")
        elif "." not in tok and first_prefix:
            resolved_ids.append(f"{first_prefix}.{tok}")
        else:
            resolved_ids.append(tok)

    fl_tokens = [t.strip() for t in re.findall(r"`([^`]+)`", file_line_cell) if t.strip()]
    if len(fl_tokens) != 1 or ":" not in fl_tokens[0]:
        errs.append(f"Invalid File & Line cell {file_line_cell!r} (expected `<path>:<line>`)")
        return matched_ids, errs

    rel_part, lines_part = fl_tokens[0].rsplit(":", 1)
    if rel_part.startswith(".../"):
        errs.append(f"Ambiguous shorthand path `{fl_tokens[0]}` (use explicit relative path)")
    line_nums_str = [s.strip() for s in lines_part.split(",") if s.strip()]
    if not all(s.isdigit() for s in line_nums_str):
        errs.append(f"Non-numeric line specifier in {file_line_cell!r}")
        return matched_ids, errs
    line_nums = [int(s) for s in line_nums_str]

    if len(resolved_ids) != len(line_nums):
        errs.append(
            f"ID/line count mismatch: {resolved_ids} vs lines {line_nums} in {file_line_cell!r}"
        )
        return matched_ids, errs

    for qid, lno in zip(resolved_ids, line_nums):
        entry = by_id.get(qid)
        if entry is None:
            errs.append(f"Unregistered or non-canonical Lean ID `{qid}`")
            continue
        matched_ids.append(qid)
        expected_file = entry["file"]
        lean_prefix = manifest["lean_subdir"].rstrip("/") + "/"
        short_expected = (
            expected_file[len(lean_prefix):]
            if expected_file.startswith(lean_prefix)
            else expected_file
        )
        if rel_part != short_expected and rel_part != expected_file:
            errs.append(
                f"File mismatch for `{qid}`: table has `{rel_part}`, "
                f"manifest expects `{short_expected}`"
            )
        if int(entry["line"]) != lno:
            errs.append(
                f"Line mismatch for `{qid}`: table has :{lno}, manifest expects :{entry['line']}"
            )
    return matched_ids, errs


def verify_paper_audit_and_dossier_tables(
    paper_path: Path | None,
    dossier_path: Path | None,
    manifest: dict,
    errors_b: list[str],
) -> None:
    """Validate `(File & Line, Qualified ID)` consistency on Paper 4 Audit Table and Dossier."""
    by_id = {e["id"]: e for e in manifest["lean_theorems"]}
    ob_ids = {
        e["id"] for e in manifest["lean_theorems"]
        if e["module"].startswith("OverlappingBoundaries")
    }

    if paper_path is not None and paper_path.is_file():
        tables = _parse_markdown_tables(paper_path.read_text(encoding="utf-8"))
        audit_rows: list[tuple[int, list[str]]] = []
        for hdr_cols, rows in tables:
            if (
                len(hdr_cols) == 4
                and "Lean Identifier" in hdr_cols
                and "File & Line" in hdr_cols
            ):
                audit_rows = rows
                break
        if not audit_rows:
            errors_b.append("[Paper:AuditTable] Could not locate 4-column Audit Table in Paper 4")
        else:
            seen_ob: set[str] = set()
            for line_no, cols in audit_rows:
                m_ids, row_errs = _resolve_table_ids_and_lines(
                    cols[1], cols[2], manifest, by_id
                )
                for err in row_errs:
                    errors_b.append(f"[Paper:AuditTable:L{line_no}] {err}")
                seen_ob.update(qid for qid in m_ids if qid in ob_ids)
            missing_ob = sorted(ob_ids - seen_ob)
            if missing_ob:
                errors_b.append(
                    f"[Paper:AuditTable] Missing {len(missing_ob)} OB1+OB2 manifest decl(s): "
                    + ", ".join(missing_ob[:10])
                )

    if dossier_path is not None and dossier_path.is_file():
        tables = _parse_markdown_tables(dossier_path.read_text(encoding="utf-8"))
        inv_rows: list[tuple[int, list[str]]] = []
        for hdr_cols, rows in tables:
            if "Qualified Lean Name" in hdr_cols and "File & Line" in hdr_cols:
                inv_rows.extend((ln, [r[1], r[2]]) for ln, r in rows)
            elif (
                "Qualified Name" in hdr_cols
                and any(c.startswith("File & Line") for c in hdr_cols)
            ):
                inv_rows.extend((ln, [r[0], r[1]]) for ln, r in rows)
        if not inv_rows:
            errors_b.append("[Dossier:Inventory] Could not locate declaration inventory tables")
        else:
            seen_ob_d: set[str] = set()
            for line_no, pair in inv_rows:
                m_ids, row_errs = _resolve_table_ids_and_lines(
                    pair[0], pair[1], manifest, by_id
                )
                for err in row_errs:
                    errors_b.append(f"[Dossier:Inventory:L{line_no}] {err}")
                seen_ob_d.update(qid for qid in m_ids if qid in ob_ids)
            missing_ob_d = sorted(ob_ids - seen_ob_d)
            if missing_ob_d:
                errors_b.append(
                    f"[Dossier:Inventory] Missing {len(missing_ob_d)} OB1+OB2 manifest decl(s): "
                    + ", ".join(missing_ob_d[:10])
                )


def build_symbol_lookup(manifest: dict) -> dict[str, list[dict]]:
    """Build lookup mapping exact IDs, aliases, and leaves to manifest entries."""
    lookup: dict[str, list[dict]] = {}
    for entry in manifest["lean_theorems"]:
        keys = {entry["id"], *entry.get("aliases", [])}
        leaf = entry["id"].split(".")[-1]
        mod_short = entry["module"].split(".")[-1]
        keys.add(leaf)
        keys.add(f"{entry['module']}.{leaf}")
        keys.add(f"{mod_short}.{leaf}")
        for key in keys:
            lookup.setdefault(key, []).append(entry)
    return lookup


def expand_brace_token(tok: str) -> list[str]:
    """Expand `Module.{a, b}` into `['Module.a', 'Module.b']`, preserving `Small.{u}`."""
    m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.']*)\.\{([^}]+)\}", tok)
    if not m:
        return [tok]
    prefix, inner = m.group(1), m.group(2)
    if "," not in inner and re.fullmatch(r"[a-z](?:_[0-9]+)?", inner.strip()):
        return [tok]
    return [f"{prefix}.{part.strip()}" for part in inner.split(",") if part.strip()]


def strip_markdown_emphasis(text: str) -> str:
    """Remove bold/italic markers so phrase checks match across formatted text."""
    return text.replace("**", "").replace("__", "").replace("*", "")


def count_valid_four_col_audit_rows(text: str) -> int:
    """Return number of valid non-empty data rows in a 4-column Premise-to-Claim Audit Table."""
    lines = text.splitlines()
    best_rows = 0
    i = 0
    while i + 1 < len(lines):
        hdr = lines[i].strip()
        sep = lines[i + 1].strip()
        if hdr.startswith("|") and hdr.endswith("|") and sep.startswith("|") and sep.endswith("|"):
            hdr_cols = [c.strip() for c in hdr.strip("|").split("|")]
            sep_cols = [c.strip() for c in sep.strip("|").split("|")]
            if (
                len(hdr_cols) == 4
                and len(sep_cols) == 4
                and all(re.fullmatch(r":?-{2,}:?", c) for c in sep_cols)
            ):
                joined = " ".join(hdr_cols).lower()
                if any(
                    k in joined
                    for k in ("claim", "thesis", "premise", "anchor", "standing", "defeater", "pillar", "theorem")
                ):
                    rows = 0
                    j = i + 2
                    while j < len(lines):
                        rline = lines[j].strip()
                        if not (rline.startswith("|") and rline.endswith("|")):
                            break
                        rcols = [c.strip() for c in rline.strip("|").split("|")]
                        if len(rcols) == 4:
                            non_empty = sum(1 for c in rcols if re.search(r"[A-Za-z0-9]", c))
                            if (
                                non_empty >= 3
                                and re.search(r"[A-Za-z0-9]", rcols[0])
                                and re.search(r"[A-Za-z0-9]", rcols[1])
                            ):
                                rows += 1
                        j += 1
                    best_rows = max(best_rows, rows)
                    i = j
                    continue
        i += 1
    return best_rows


def split_claim_units(text: str) -> list[tuple[int, str]]:
    """Split markdown into per-row / per-sentence units so cues never bleed across sentences."""
    units: list[tuple[int, str]] = []
    lines = text.splitlines()
    for line_no, raw_line in enumerate(lines, 1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        if stripped.startswith("|") and stripped.endswith("|"):
            units.append((line_no, raw_line))
            continue

        masked_chars = list(raw_line)
        in_bt = False
        for idx, ch in enumerate(masked_chars):
            if ch == "`":
                in_bt = not in_bt
            elif in_bt:
                masked_chars[idx] = "X"
        masked = "".join(masked_chars)

        start = 0
        for m in re.finditer(r"([.!?])\s+(?=[A-Z0-9`\"'(\[])", masked):
            prefix = masked[start : m.start() + 1]
            if _NON_BOUNDARY_ABBREV_RE.search(prefix):
                continue
            seg = raw_line[start : m.start() + 1].strip()
            if seg:
                units.append((line_no, seg))
            start = m.end()
        tail = raw_line[start:].strip()
        if tail:
            units.append((line_no, tail))
    return units


def scan_document(
    doc_path: Path,
    manifest: dict,
    lookup: dict[str, list[dict]],
    errors: list[str],
    *,
    require_audit_table: bool,
) -> dict:
    """Run Layer B prose lint, token coverage, audit table, and Firewall/Tier-3 checks."""
    raw = doc_path.read_text(encoding="utf-8")
    words = len(raw.split())
    lines = len(raw.splitlines())
    rel_name = doc_path.name
    label = f"Paper:{rel_name}" if require_audit_table else f"Doc:{rel_name}"

    audit_rows = 0
    if require_audit_table:
        audit_rows = count_valid_four_col_audit_rows(raw)
        if audit_rows < 1:
            errors.append(
                f"[{label}] Missing or empty 4-column Premise-to-Claim Audit Table "
                "(need >= 1 non-empty data row)"
            )

    units = split_claim_units(raw)
    q_items = manifest["quarantined_items"]
    quarantine_cues = (
        "quarantine", "banned", "non-evidence", "not cited", "neither", "nor",
        "never", "no prediction", "defect", "unrun", "dropped", "synthetic",
        "not empirical", "excludes", "excluding", "excluded", "exclude",
        "retired", "defeat", "failed", "not real alignment",
    )
    neg_cues = (
        "not", "never", "neither", "nor", "refuse", "reject", "trap", "demot",
        "dismiss", "instead of", "rather than", "must not", "do not", "ban",
        "forbid", "prohibit", "avoid", "cannot",
    )

    for line_no, unit_raw in units:
        unit_norm = strip_markdown_emphasis(unit_raw)
        unit_low = unit_norm.lower()

        # 1. Banned prose phrases / clichés
        for item in q_items.get("banned_prose_phrases", []):
            phrase = item["phrase"]
            cues = [c.lower() for c in item["negation_window_cues"]]
            if re.search(re.escape(phrase), unit_norm, re.IGNORECASE):
                if not any(cue in unit_low for cue in cues):
                    errors.append(
                        f"[{label}:L{line_no}] Unnegated banned phrase `{phrase}` in sentence/row"
                    )

        # 2. Firewall 1: no live empirical IR / war dataset / RL benchmark validation claim for OB1+OB2
        for item in q_items.get("firewall1_no_empirical_ir_claims", []):
            cues = [c.lower() for c in item["negation_window_cues"]]
            for pat in item.get("forbidden_patterns", []):
                if re.search(re.escape(pat), unit_norm, re.IGNORECASE):
                    if not any(cue in unit_low for cue in cues):
                        errors.append(
                            f"[{label}:L{line_no}] Firewall 1 violation `{pat}` without "
                            "purely-formal/zero-dataset disclaimer in sentence/row"
                        )
        if re.search(
            r"\b(?:OverlappingBoundaries|StoppingConflict|OB1|OB2)\b",
            unit_norm,
        ) and re.search(
            r"(?:empirically\s+(?:validated|verified|confirmed|tested|supported)|"
            r"live\s+empirical\s+(?:validation|data|dataset|test|benchmark)|"
            r"real[- ]world\s+(?:conflict|crisis|ir)\s+(?:dataset|validation|benchmark)|"
            r"(?:llm|rl)\s+(?:simulation|benchmark)\s+(?:confirmed|validated|passed))",
            unit_norm,
            re.IGNORECASE,
        ):
            fw1_cues = (
                "no ", "zero", "not", "never", "neither", "nor", "without", "absent",
                "lack", "purely formal", "pure stratum 1", "stratum 1", "falsifier",
                "would be falsified", "fails empirical", "empirical transfer",
                "pre-registered", "quarantine", "ban", "forbid", "prohibit",
            )
            if not any(cue in unit_low for cue in fw1_cues):
                errors.append(
                    f"[{label}:L{line_no}] Affirmative empirical-validation claim for OB1+OB2 "
                    "without Stratum-1/zero-dataset/falsifier caveat"
                )

        # 3. Firewall 2 / Oversold L0 combinators
        for item in q_items.get("oversold_l0_combinators", []):
            for pat_str in item.get("forbidden_claim_patterns", []):
                if re.search(re.escape(pat_str), unit_norm, re.IGNORECASE):
                    if not any(c in unit_low for c in neg_cues):
                        errors.append(
                            f"[{label}:L{line_no}] Firewall 2 / oversold L0 pattern `{pat_str}` "
                            "without negation in sentence/row"
                        )

        # 4. Tier 3 Zuozhuan non-etymology rule
        for item in q_items.get("tier3_zuozhuan_rules", []):
            cues = [c.lower() for c in item["negation_window_cues"]]
            for pat_str in item.get("forbidden_etymology_patterns", []):
                if re.search(re.escape(pat_str), unit_norm, re.IGNORECASE):
                    if not any(c in unit_low for c in cues):
                        errors.append(
                            f"[{label}:L{line_no}] Tier 3 Zuozhuan etymology overclaim `{pat_str}` "
                            "without non-paleographic disclaimer in sentence/row"
                        )

        # 5. Unflagged quarantined Lean symbols
        for item in q_items.get("banned_lean_symbols", []):
            sym = item["symbol"]
            cues = [c.lower() for c in item["allowed_flag_keywords"]]
            if re.search(r"\b" + re.escape(sym) + r"\b", unit_raw):
                if not any(cue in unit_low for cue in cues):
                    errors.append(
                        f"[{label}:L{line_no}] Unflagged quarantined symbol `{sym}` in sentence/row"
                    )

        # 6. Quarantined empirical non-evidence citations
        for item in q_items.get("banned_empirical_exhibits", []):
            terms: list[str] = []
            if item["id"] == "IN1":
                terms = ["IN1", "direction-installation"]
            elif item["id"] == "B4":
                terms = ["NASL-B4", "FAIL_high_lr", "FAIL_long_lag"]
            elif item["id"] == "bespoke_synthetic_labs":
                terms = list(item["labs"])
            for term in terms:
                if re.search(r"\b" + re.escape(term) + r"\b", unit_raw):
                    if not any(q in unit_low for q in quarantine_cues):
                        errors.append(
                            f"[{label}:L{line_no}] Quarantined non-evidence `{term}` cited "
                            "without explicit quarantine/non-evidence disclaimer"
                        )

        # 7. `x + f(x)` overclaims: theorem claims AND affirmative erasure-prevention / guarantee claims
        if re.search(r"x\s*\+\s*f\(x\)", unit_norm):
            if "theorem" in unit_low and not any(
                c in unit_low
                for c in (
                    "analogy", "not a proved", "not a lean theorem",
                    "not as a proved", "rather than a lean theorem",
                    "not a theorem", "never", "none of", "banned",
                )
            ):
                errors.append(
                    f"[{label}:L{line_no}] `x + f(x)` mentioned near `theorem` without "
                    "illustrative-analogy caveat in sentence/row"
                )
            erasure_overclaim_re = re.compile(
                r"(?:prevents?\s+(?:representational\s+)?erasure|"
                r"blocks?\s+(?:representational\s+)?erasure|"
                r"eliminates?\s+(?:representational\s+)?erasure|"
                r"ensures?\s+(?:that\s+)?perturbations?|"
                r"ensures?\s+signal|"
                r"guarantees?\s+(?:that|preservation|signal|viability)|"
                r"(?:always|unconditionally)\s+preserves?)",
                re.IGNORECASE,
            )
            if erasure_overclaim_re.search(unit_norm):
                if not any(
                    c in unit_low
                    for c in (
                        "not", "never", "neither", "cannot", "can't", "fails to",
                        "without", "nor", "does not", "do not", "false", "refuted",
                        "wall", "counterexample", "cannot guarantee", "neither prevents",
                    )
                ):
                    errors.append(
                        f"[{label}:L{line_no}] Affirmative `x + f(x)` erasure-prevention or "
                        "preservation guarantee claim without negation in sentence/row"
                    )

    # 8. Backticked Lean token verification (brace expansion + PascalCase + manifest lookup)
    prose = re.sub(r"```.*?```", "", raw, flags=re.DOTALL)
    raw_tokens = sorted(set(re.findall(r"`([^`\n]+)`", prose)))
    unregistered: list[str] = []
    mods_set = {e["module"] for e in manifest["lean_theorems"]}
    mods_short = {e["module"].split(".")[-1] for e in manifest["lean_theorems"]}

    for raw_tok in raw_tokens:
        for tok in expand_brace_token(raw_tok):
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']+", tok):
                continue
            if tok.endswith((".lean", ".json", ".py", ".md", ".yaml", ".jsonl", ".svg", ".toml", ".txt", ".out", ".csv", ".log")):
                continue
            if tok.isupper() or re.fullmatch(r"[0-9a-f]{7,}(?:\.\.\.)?", tok):
                continue
            is_pascal = bool(re.fullmatch(r"[A-Z][A-Za-z0-9']*", tok))
            if "_" not in tok and "." not in tok and not is_pascal:
                continue
            if (
                tok in BENIGN_BACKTICK_TOKENS
                or tok in KNOWN_MODULES_AND_NAMESPACES
                or tok in mods_set
                or tok in mods_short
            ):
                continue
            if not lookup.get(tok):
                unregistered.append(tok)

    if unregistered:
        errors.append(
            f"[{label}] Unregistered backticked Lean-style symbols ({len(unregistered)}): "
            + ", ".join(sorted(set(unregistered))[:25])
        )

    return {
        "file": rel_name,
        "words": words,
        "lines": lines,
        "audit_rows": audit_rows,
        "unregistered": sorted(set(unregistered)),
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Verify Paper 4 (Stopping Conflict From Within / 止戈) against CITATION-MANIFEST.json"
    )
    default_root = Path(__file__).resolve().parents[3]
    ap.add_argument("--root", type=Path, default=default_root, help="Repository / portfolio worktree root")
    ap.add_argument(
        "--ob-root",
        type=Path,
        default=None,
        help="Deprecated optional OverlappingBoundaries root override (defaults to --root now that OB1+OB2 landed on main)",
    )
    ap.add_argument(
        "--require-paper",
        action="store_true",
        help="Fail if paper4-stopping-conflict-from-within.md is missing",
    )
    ap.add_argument("--skip-sha", action="store_true", help="Skip receipt source_sha256 verification")
    ap.add_argument("--skip-git", action="store_true", help="Skip OB git commit provenance check")
    args = ap.parse_args()

    root = args.root.resolve()
    paper_dir = root / "papers/stopping-conflict-zhige"
    manifest_path = paper_dir / "companion/CITATION-MANIFEST.json"
    if not manifest_path.is_file():
        print(f"ERROR: Missing manifest at {manifest_path}", file=sys.stderr)
        return 1

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    lean_subdir = manifest["lean_subdir"]
    expected_tc = manifest.get("toolchain", "")
    expected_lv = manifest.get("lean_version", "")
    expected_ml = manifest.get("mathlib_revision", "")

    errors_a: list[str] = []
    errors_b: list[str] = []
    notices: list[str] = []

    if args.skip_sha:
        notices.append("WARNING: --skip-sha active; source_sha256 digests were NOT verified!")

    main_reader = SourceReader(root)

    # --- LAYER A: Hard Formal, Receipt, SHA-256 & Provenance Checks ---
    ob_dir, ob_source_desc = resolve_ob_source(
        root, args.ob_root, lean_subdir, errors_a, notices
    )
    main_theorems = [e for e in manifest["lean_theorems"] if e["status"] == "main"]
    ob_theorems = [
        e for e in main_theorems if e["module"].startswith("OverlappingBoundaries")
    ]
    inherited_theorems = [
        e for e in main_theorems if not e["module"].startswith("OverlappingBoundaries")
    ]
    ob_extra = [f"{lean_subdir}/overlapping-boundaries/OverlappingBoundaries.lean"]

    if args.ob_root is not None and ob_dir is not None and ob_dir != root:
        inh_receipt_defs = [
            r for r in manifest["main_receipts"] if r["id"] != "overlapping-boundaries"
        ]
        ob_receipt_defs = [
            r for r in manifest["main_receipts"] if r["id"] == "overlapping-boundaries"
        ]
        inh_ok, inh_rec_decls = verify_receipts(
            inh_receipt_defs,
            main_reader,
            lean_subdir,
            expected_tc,
            expected_lv,
            expected_ml,
            "main-receipts",
            errors_a,
            verify_sha=not args.skip_sha,
        )
        inh_verified, inh_files = verify_lean_entries(
            inherited_theorems,
            main_reader,
            "main-inherited",
            errors_a,
            receipt_decls=inh_rec_decls,
        )
        ob_reader = SourceReader(ob_dir)
        ob_ok, ob_rec_decls = verify_receipts(
            ob_receipt_defs,
            ob_reader,
            lean_subdir,
            expected_tc,
            expected_lv,
            expected_ml,
            "OB-receipt",
            errors_a,
            verify_sha=not args.skip_sha,
        )
        ob_verified, ob_files = verify_lean_entries(
            ob_theorems,
            ob_reader,
            "OB1+OB2",
            errors_a,
            receipt_decls=ob_rec_decls,
            extra_scan_files=ob_extra,
        )
        main_receipts_ok = inh_ok + ob_ok
        main_verified = inh_verified + ob_verified
        main_files = inh_files + ob_files
    else:
        main_receipts_ok, main_rec_decls = verify_receipts(
            manifest["main_receipts"],
            main_reader,
            lean_subdir,
            expected_tc,
            expected_lv,
            expected_ml,
            "main-receipts",
            errors_a,
            verify_sha=not args.skip_sha,
        )
        main_verified, main_files = verify_lean_entries(
            main_theorems,
            main_reader,
            "main",
            errors_a,
            receipt_decls=main_rec_decls,
            extra_scan_files=ob_extra,
        )

    ob_git_note = "unavailable"
    if ob_dir is not None:
        ob_prov = manifest.get("ob_provenance", {})
        commits_to_check = dict(ob_prov.get("commits", {}))
        landed_sha = ob_prov.get("landed_main_commit")
        if landed_sha and ob_dir == root:
            commits_to_check["landed_main"] = landed_sha
        ob_git_note = check_ob_git_provenance(
            ob_dir,
            commits_to_check,
            errors_a,
            skip_git=args.skip_git,
        )

    # --- LAYER B: Manuscript & Companion Prose Lint / Tokens / Firewall & Tier-3 Checks ---
    lookup = build_symbol_lookup(manifest)
    doc_reports: list[dict] = []

    paper4_path = paper_dir / "paper4-stopping-conflict-from-within.md"
    if paper4_path.is_file():
        rep = scan_document(paper4_path, manifest, lookup, errors_b, require_audit_table=True)
        rep["status"] = "AUDITED"
        doc_reports.append(rep)
    else:
        msg = f"Missing manuscript: {paper4_path}"
        if args.require_paper:
            errors_b.append(f"[Paper] {msg}")
        else:
            notices.append(f"SKIPPED missing {paper4_path.name} (--require-paper off)")
        doc_reports.append({"file": paper4_path.name, "status": "MISSING (skipped)"})

    readme_path = paper_dir / "README.md"
    if readme_path.is_file():
        rep = scan_document(readme_path, manifest, lookup, errors_b, require_audit_table=False)
        rep["status"] = "AUDITED"
        doc_reports.append(rep)
    else:
        notices.append("SKIPPED missing README.md (not present yet)")
        doc_reports.append({"file": "README.md", "status": "MISSING (skipped)"})

    dossier_path = paper_dir / "companion/DOSSIER-OB-FORMAL.md"
    if dossier_path.is_file():
        rep = scan_document(dossier_path, manifest, lookup, errors_b, require_audit_table=False)
        rep["status"] = "AUDITED"
        doc_reports.append(rep)
    else:
        errors_b.append(f"[Docs] Missing companion dossier: {dossier_path}")
        doc_reports.append({"file": "DOSSIER-OB-FORMAL.md", "status": "MISSING"})

    referee_path = paper_dir / "companion/REFEREE-GUIDE.md"
    if referee_path.is_file():
        rep = scan_document(referee_path, manifest, lookup, errors_b, require_audit_table=False)
        rep["status"] = "AUDITED"
        doc_reports.append(rep)
    else:
        errors_b.append(f"[Docs] Missing companion doc: {referee_path}")
        doc_reports.append({"file": "REFEREE-GUIDE.md", "status": "MISSING"})

    verify_paper_audit_and_dossier_tables(
        paper4_path if paper4_path.is_file() else None,
        dossier_path if dossier_path.is_file() else None,
        manifest,
        errors_b,
    )

    # --- Report ---
    print("=== Paper 4 (止戈 / Stopping Conflict From Within) Claim Verification Report ===")
    print(f"Worktree root      : {root}")
    print(f"OB1+OB2 source     : {ob_source_desc} ({ob_git_note})")
    if notices:
        print("Notices / Skips    :")
        for n in notices:
            print(f"  ! {n}")

    print("\n--- Layer A: Hard Formal, Receipt, SHA-256 & Provenance Checks ---")
    print(
        f"Main Lean decls    : {main_verified}/{len(main_theorems)} verified "
        f"(line + kind + receipt ID + axiom profile) across {main_files} files "
        f"[{len(ob_theorems)} OB1+OB2 + {len(inherited_theorems)} inherited] "
        "(0 sorry/admit/axiom/native_decide/unsafe)"
    )
    utc_by_id = {r["id"]: r.get("utc", "") for r in manifest["main_receipts"]}
    print(
        f"Main JSON receipts : {main_receipts_ok}/{len(manifest['main_receipts'])} "
        f"schema-verified (becoming UTC {utc_by_id.get('becoming', '')} + OB UTC {utc_by_id.get('overlapping-boundaries', '')}; "
        "lean_version + mathlib + SHA-256 + 0 sorryAx + approved axioms)"
    )
    print(
        f"Total Lean decls   : {main_verified}/{len(manifest['lean_theorems'])} verified"
    )
    print(
        f"Layer A status     : {'PASS (0 errors)' if not errors_a else f'FAIL ({len(errors_a)} error(s))'}"
    )

    print("\n--- Layer B: Manuscript & Companion Prose Lint, Tokens & Firewalls ---")
    for rep in doc_reports:
        if rep["status"] != "AUDITED":
            print(f"  - {rep['file']}: {rep['status']}")
        else:
            audit_info = f", {rep['audit_rows']} audit-table rows" if rep["audit_rows"] else ""
            print(f"  - {rep['file']}: {rep['words']} words, {rep['lines']} lines{audit_info}")
    print(
        f"Layer B status     : {'PASS (0 lint failures)' if not errors_b else f'FAIL ({len(errors_b)} lint failure(s))'}"
    )

    if errors_a or errors_b:
        if errors_a:
            print(f"\nLAYER A FAILURES ({len(errors_a)}):")
            for err in errors_a:
                print(f"  [A] ERROR: {err}")
        if errors_b:
            print(f"\nLAYER B LINT FAILURES ({len(errors_b)}):")
            for err in errors_b:
                print(f"  [B] ERROR: {err}")
        return 1

    print("\nALL LAYER A HARD CHECKS AND LAYER B PROSE LINT CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
