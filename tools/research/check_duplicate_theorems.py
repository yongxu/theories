#!/usr/bin/env python3
"""Cross-package duplicate theorem detector and monotonic ratchet checker.

Scans all active Lean packages listed in `periphery-manifest.json` (excluding
`.lake` and `becoming/`), extracts authored `theorem` and `lemma` declarations,
identifies short names (and optionally normalized signatures/bodies) duplicated
across distinct packages, and enforces a monotonic ratchet baseline so duplicate
boilerplate theorems can only decrease over time.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Iterable

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_ROOT = REPO_ROOT / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean"
MANIFEST_PATH = LEAN_ROOT / "periphery-manifest.json"
EXCLUDED_TOP_DIRS = frozenset({".lake", "becoming"})

# Post-subtraction monotonic ratchet baseline (updated downward after subtraction passes).
# Enforces observed <= baseline on all four metrics.
RATCHET_BASELINE: dict[str, int] = {
    "duplicate_short_names": 202,
    "excess_occurrences": 237,
    "init_only_duplicate_short_names": 47,
    "init_only_excess_occurrences": 52,
}

_DECL_MODIFIERS = (
    r"(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)"
)
_IN_PREFIX = r"(?:(?:open|variable|universes?|include|omit|set_option)\b.*?\bin\s+)*"
DECL_HEADER_RE = re.compile(
    rf"^\s*{_IN_PREFIX}(?:{_DECL_MODIFIERS}\s+)*(theorem|lemma)\b(.*)$"
)
IDENT_RE = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")
WHITESPACE_RE = re.compile(r"\s+")


@dataclass(frozen=True)
class TheoremOccurrence:
    package: str
    mathlib: bool
    rel_path: str
    line: int
    kind: str
    raw_name: str
    short_name: str
    signature_sha256: str


def strip_comments_and_strings(text: str) -> str:
    """Replace Lean comments (`--`, nested `/- ... -/`) and string literals with spaces, preserving newlines."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = text[i]
                out.append("\n" if c == "\n" else " ")
                if c == "\\" and i + 1 < n:
                    i += 1
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
                    continue
                i += 1
                if c == '"':
                    break
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _normalize_signature(lines: list[str], start_idx: int, rest_after_kw: str) -> str:
    """Extract a normalized signature snippet up to `:=` or `where` for optional structural matching."""
    parts = [rest_after_kw]
    for j in range(start_idx + 1, min(len(lines), start_idx + 12)):
        line = lines[j]
        parts.append(line)
        if ":=" in line or re.search(r"\bwhere\b", line):
            break
    joined = " ".join(parts)
    if ":=" in joined:
        joined = joined.split(":=", 1)[0]
    m_where = re.search(r"\bwhere\b", joined)
    if m_where is not None:
        joined = joined[: m_where.start()]
    # Strip the declaration's own name so structurally identical renamed helpers can be hashed.
    joined = WHITESPACE_RE.sub(" ", joined).strip()
    m_ident = IDENT_RE.match(joined)
    if m_ident is not None:
        joined = joined[m_ident.end() :].strip()
    return joined


def scan_lean_source(text: str, *, package: str, mathlib: bool, rel_path: str) -> list[TheoremOccurrence]:
    """Extract theorem/lemma declarations from Lean source text."""
    stripped = strip_comments_and_strings(text)
    lines = stripped.splitlines()
    occurrences: list[TheoremOccurrence] = []
    for idx, line in enumerate(lines):
        m = DECL_HEADER_RE.match(line)
        if m is None:
            continue
        kind, rest = m.group(1), m.group(2).strip()
        if not rest:
            for lookahead in range(idx + 1, min(len(lines), idx + 4)):
                cand = lines[lookahead].strip()
                if cand:
                    rest = cand
                    break
        m_name = IDENT_RE.match(rest)
        if m_name is None:
            continue
        raw_name = m_name.group(0)
        if raw_name in {":", ":=", "(", "[", "{", "⦃"}:
            continue
        short_name = raw_name.rsplit(".", 1)[-1]
        norm_sig = _normalize_signature(lines, idx, rest)
        sig_hash = hashlib.sha256(norm_sig.encode("utf-8")).hexdigest()[:16]
        occurrences.append(
            TheoremOccurrence(
                package=package,
                mathlib=mathlib,
                rel_path=rel_path,
                line=idx + 1,
                kind=kind,
                raw_name=raw_name,
                short_name=short_name,
                signature_sha256=sig_hash,
            )
        )
    return occurrences


def discover_active_packages(
    manifest_path: Path = MANIFEST_PATH,
    lean_root: Path = LEAN_ROOT,
) -> list[tuple[str, bool, list[Path]]]:
    """Return sorted `(package_id, uses_mathlib, lean_files)` for active periphery packages."""
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    modules = manifest.get("modules", [])
    if not isinstance(modules, list):
        raise ValueError("Invalid periphery-manifest.json: 'modules' must be a list")

    pkg_mathlib: dict[str, bool] = {}
    single_file_pkgs: dict[str, Path] = {}
    dir_pkgs: set[str] = set()

    for entry in modules:
        if not isinstance(entry, dict):
            continue
        if entry.get("archived") or entry.get("active") is False:
            continue
        src = entry.get("source")
        if not isinstance(src, str) or not src:
            continue
        top = src.split("/", 1)[0]
        if top in EXCLUDED_TOP_DIRS:
            continue
        pkg_id = top
        uses_mathlib = bool(entry.get("mathlib", False))
        pkg_mathlib[pkg_id] = pkg_mathlib.get(pkg_id, False) or uses_mathlib
        if "/" in src:
            dir_pkgs.add(pkg_id)
        else:
            single_file_pkgs[pkg_id] = lean_root / src

    discovered: list[tuple[str, bool, list[Path]]] = []
    for pkg_id in sorted(pkg_mathlib):
        if pkg_id in dir_pkgs:
            pkg_dir = lean_root / pkg_id
            files = sorted(
                p
                for p in pkg_dir.rglob("*.lean")
                if ".lake" not in p.relative_to(pkg_dir).parts
            )
        else:
            fpath = single_file_pkgs[pkg_id]
            files = [fpath] if fpath.is_file() else []
        discovered.append((pkg_id, pkg_mathlib[pkg_id], files))
    return discovered


def _summarize_group(
    occurrences: Iterable[TheoremOccurrence],
    *,
    include_signatures: bool = False,
) -> dict[str, object]:
    by_name: dict[str, list[TheoremOccurrence]] = defaultdict(list)
    by_sig: dict[str, list[TheoremOccurrence]] = defaultdict(list)
    occ_list = list(occurrences)
    for occ in occ_list:
        by_name[occ.short_name].append(occ)
        if include_signatures and occ.signature_sha256:
            by_sig[occ.signature_sha256].append(occ)

    dup_items: list[dict[str, object]] = []
    excess = 0
    for short_name, items in sorted(by_name.items()):
        pkgs = sorted({it.package for it in items})
        if len(pkgs) < 2:
            continue
        excess += len(pkgs) - 1
        dup_items.append(
            {
                "short_name": short_name,
                "package_count": len(pkgs),
                "packages": pkgs,
                "locations": [f"{it.rel_path}:{it.line}" for it in items],
            }
        )
    dup_items.sort(key=lambda d: (-int(d["package_count"]), str(d["short_name"])))

    result: dict[str, object] = {
        "occurrence_count": len(occ_list),
        "duplicate_short_names": len(dup_items),
        "excess_occurrences": excess,
        "duplicates": dup_items,
    }
    if include_signatures:
        sig_dups: list[dict[str, object]] = []
        for sig_hash, items in sorted(by_sig.items()):
            pkgs = sorted({it.package for it in items})
            if len(pkgs) < 2:
                continue
            sig_dups.append(
                {
                    "signature_sha256": sig_hash,
                    "package_count": len(pkgs),
                    "names": sorted({it.short_name for it in items}),
                    "packages": pkgs,
                    "locations": [f"{it.rel_path}:{it.line}" for it in items],
                }
            )
        sig_dups.sort(key=lambda d: (-int(d["package_count"]), str(d["signature_sha256"])))
        result["duplicate_signatures"] = len(sig_dups)
        result["signature_duplicates"] = sig_dups
    return result


def analyze_packages(
    manifest_path: Path = MANIFEST_PATH,
    lean_root: Path = LEAN_ROOT,
    *,
    include_signatures: bool = False,
) -> dict[str, object]:
    """Scan all active packages and summarize cross-package duplicate theorems."""
    packages = discover_active_packages(manifest_path=manifest_path, lean_root=lean_root)
    all_occ: list[TheoremOccurrence] = []
    init_occ: list[TheoremOccurrence] = []

    for pkg_id, uses_mathlib, files in packages:
        for fpath in files:
            rel_path = str(fpath.relative_to(lean_root))
            text = fpath.read_text(encoding="utf-8")
            occs = scan_lean_source(text, package=pkg_id, mathlib=uses_mathlib, rel_path=rel_path)
            all_occ.extend(occs)
            if not uses_mathlib:
                init_occ.extend(occs)

    all_summary = _summarize_group(all_occ, include_signatures=include_signatures)
    init_summary = _summarize_group(init_occ, include_signatures=include_signatures)
    metrics = {
        "duplicate_short_names": int(all_summary["duplicate_short_names"]),
        "excess_occurrences": int(all_summary["excess_occurrences"]),
        "init_only_duplicate_short_names": int(init_summary["duplicate_short_names"]),
        "init_only_excess_occurrences": int(init_summary["excess_occurrences"]),
    }
    return {
        "package_count": len(packages),
        "init_only_package_count": sum(1 for _, m, _ in packages if not m),
        "metrics": metrics,
        "all_packages": all_summary,
        "init_only_packages": init_summary,
    }


def check_ratchet(
    report: dict[str, object],
    baseline: dict[str, int] = RATCHET_BASELINE,
) -> tuple[bool, list[str]]:
    """Return `(passed, violations)` comparing observed duplicate counts against `baseline`."""
    metrics = report["metrics"]
    if not isinstance(metrics, dict):
        raise ValueError("Report missing 'metrics' dictionary")
    violations: list[str] = []
    for key, limit in baseline.items():
        observed = int(metrics[key])
        if observed > limit:
            violations.append(f"{key}: observed {observed} exceeds ratchet baseline {limit}")
    return (not violations, violations)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=MANIFEST_PATH)
    parser.add_argument("--lean-root", type=Path, default=LEAN_ROOT)
    parser.add_argument("--include-signatures", action="store_true", help="Also group identical-signature helpers")
    parser.add_argument("--check", action="store_true", help="Enforce monotonic ratchet baseline (exit 1 on regression)")
    parser.add_argument("--json", action="store_true", help="Print full JSON report")
    args = parser.parse_args(argv)

    report = analyze_packages(
        manifest_path=args.manifest,
        lean_root=args.lean_root,
        include_signatures=args.include_signatures,
    )
    passed, violations = check_ratchet(report)
    report["ratchet_baseline"] = dict(RATCHET_BASELINE)
    report["ratchet_passed"] = passed
    report["ratchet_violations"] = violations

    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        metrics = report["metrics"]
        print(
            json.dumps(
                {
                    "status": "passed" if passed else "failed",
                    "package_count": report["package_count"],
                    "init_only_package_count": report["init_only_package_count"],
                    "metrics": metrics,
                    "ratchet_baseline": RATCHET_BASELINE,
                    "ratchet_violations": violations,
                },
                ensure_ascii=False,
            )
        )
    return 0 if (not args.check or passed) else 1


if __name__ == "__main__":
    raise SystemExit(main())
