#!/usr/bin/env python3
"""Shared fail-closed Lean receipt & signature anchor resolver (pure stdlib).

AI-written (28 November 2026). Single source of truth imported by `wisdom_ir.py`,
`daoli_rosetta.py`, and the unified `daoli` CLI (`--verify-lean`):
  - Collects exact full-qualified Lean declarations strictly from `status == "passed"`
    verification receipts (`becoming-verification.json`, all `periphery-manifest.json`
    receipts, and validated local 0-axiom receipts) while verifying live `source_sha256`.
  - Extracts the exact Lean header signature (binders, hypotheses, return type up to `:=`
    or `where`) and line range directly from the verified `.lean` source using a comment-
    and string-aware namespace scanner, preventing manual prose-vs-Lean premise drift.
"""
from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[2]
LEAN_REL = Path("experiments/integrated-correction/general-framework/generative-basis/lean")

SCOPE_OPEN = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*([^\s]*)")
MUTUAL_OPEN = re.compile(r"^\s*mutual\s*$")
SCOPE_END = re.compile(r"^\s*end(?:\s+([^\s]+))?\s*$")
DECL_HDR = re.compile(
    r"^\s*(?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)\s+)*"
    r"(theorem|def|abbrev|structure|inductive|instance)\b(.*)$"
)
DECL_NAME = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")


@dataclass(frozen=True)
class VerifiedAnchor:
    name: str
    module: str
    kind: str
    layer: str
    axioms: tuple[str, ...]
    source_rel: str
    receipt_rel: str
    sha256: str
    line_start: int | None = None
    line_end: int | None = None
    signature: str = ""

    def axiom_badge(self) -> str:
        if not self.axioms:
            return "0 axioms (Init)"
        return f"Mathlib [{', '.join(self.axioms)}]"


def strip_comments_and_strings(source: str) -> str:
    """Strip Lean comments and string literals while preserving exact line breaks."""
    out: list[str] = []
    i, depth, quoted = 0, 0, False
    n = len(source)
    while i < n:
        ch = source[i]
        pair = source[i : i + 2]
        if depth > 0:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif quoted:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            else:
                if ch == '"':
                    quoted = False
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif pair == "--":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            quoted = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _find_signature_end(code_lines: list[str], start_idx: int) -> tuple[int, int]:
    """Return `(end_line_idx, col_cutoff)` before top-level `:=`, `where`, or `| ` match.

    Tracks `let`/`have` bindings inside theorem types so `theorem foo : let q := ...; P := by`
    does not truncate at the inner `let` binding's `:=`.
    """
    paren = brace = bracket = 0
    seen_type_colon = False
    pending_local_assign = 0
    for idx in range(start_idx, min(len(code_lines), start_idx + 240)):
        line = code_lines[idx]
        if idx > start_idx and paren == 0 and brace == 0 and bracket == 0 and pending_local_assign == 0:
            stripped = line.lstrip()
            if stripped.startswith("| "):
                return idx - 1, len(code_lines[idx - 1])
        j = 0
        n = len(line)
        while j < n:
            ch = line[j]
            if ch in "([":
                if ch == "(":
                    paren += 1
                else:
                    bracket += 1
            elif ch in ")]":
                if ch == ")":
                    paren = max(0, paren - 1)
                else:
                    bracket = max(0, bracket - 1)
            elif ch in "{⦃":
                brace += 1
            elif ch in "}⦄":
                brace = max(0, brace - 1)
            elif paren == 0 and brace == 0 and bracket == 0:
                if line[j : j + 2] == ":=":
                    if pending_local_assign > 0:
                        pending_local_assign -= 1
                        j += 2
                        continue
                    return idx, j
                if ch == ":" and line[j : j + 2] != "::" and (j == 0 or line[j - 1] != ":"):
                    seen_type_colon = True
                if seen_type_colon and (j == 0 or not (line[j - 1].isalnum() or line[j - 1] == "_")):
                    if re.match(r"(?:let|have)\b", line[j:]):
                        pending_local_assign += 1
                if pending_local_assign == 0 and (j == 0 or not (line[j - 1].isalnum() or line[j - 1] == "_")):
                    if re.match(r"where\b", line[j:]):
                        return idx, j
            j += 1
    end_i = min(len(code_lines) - 1, start_idx + 200)
    return end_i, len(code_lines[end_i])


def extract_lean_signature(source_text: str, full_name: str) -> tuple[int | None, int | None, str]:
    """Locate `full_name` in `source_text` and extract its compact Lean header signature."""
    raw_lines = source_text.splitlines()
    code_lines = strip_comments_and_strings(source_text).splitlines()
    scopes: list[tuple[str, str]] = []
    for idx, line in enumerate(code_lines):
        sm = SCOPE_OPEN.match(line)
        if sm:
            scopes.append((sm.group(1), sm.group(2)))
            continue
        if MUTUAL_OPEN.match(line):
            scopes.append(("mutual", ""))
            continue
        if SCOPE_END.match(line):
            if scopes:
                scopes.pop()
            continue
        dm = DECL_HDR.match(line)
        if not dm:
            continue
        kind, rest = dm.group(1), dm.group(2).strip()
        if kind == "instance":
            rest = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", rest)
        nm = DECL_NAME.match(rest)
        if not nm:
            continue
        raw_ident = nm.group(0).split(".{")[0].rstrip(".")
        if raw_ident.startswith("_root_."):
            cand = raw_ident[len("_root_.") :]
        else:
            prefix = ".".join(n for k, n in scopes if k == "namespace" and n)
            cand = f"{prefix}.{raw_ident}" if prefix else raw_ident
        if cand == full_name:
            end_idx, cutoff = _find_signature_end(code_lines, idx)
            parts: list[str] = []
            for k in range(idx, end_idx + 1):
                seg = raw_lines[k][:cutoff] if k == end_idx else raw_lines[k]
                seg = re.sub(r"--.*$", "", seg).strip()
                if seg:
                    parts.append(seg)
            sig = " ".join(parts)
            sig = re.sub(r"\s+", " ", sig).strip()
            return idx + 1, end_idx + 1, sig
    return None, None, ""


def _ingest_receipt(
    repo_root: Path,
    receipt_path: Path,
    lean_base: Path,
    index: dict[str, VerifiedAnchor],
    *,
    strict_sha: bool = True,
) -> None:
    if not receipt_path.is_file():
        return
    data = json.loads(receipt_path.read_text(encoding="utf-8"))
    if data.get("status") != "passed":
        return
    source_paths: dict[str, str] = data.get("source_paths") or {}
    source_sha: dict[str, str] = data.get("source_sha256") or {}
    receipt_rel = receipt_path.relative_to(repo_root).as_posix()

    raw_modules = data.get("modules", [])
    if isinstance(raw_modules, dict):
        mod_iter = []
        for mk, mv in raw_modules.items():
            if not isinstance(mv, dict):
                continue
            authored = mv.get("authored_theorems")
            authored_map = authored if isinstance(authored, dict) else {}
            mv_decls = mv.get("declarations")
            if isinstance(mv_decls, list):
                decls_list = mv_decls
            else:
                decls_list = [
                    {"name": d_name, "kind": "theorem", "axioms": d_ax if isinstance(d_ax, list) else []}
                    for d_name, d_ax in authored_map.items()
                ]
            mod_iter.append({
                "module": mk,
                "layer": data.get("architecture_layer", data.get("package", "")),
                "file": mv.get("file", ""),
                "axiom_dependencies": authored_map,
                "declarations": decls_list,
            })
    elif isinstance(raw_modules, list):
        mod_iter = raw_modules
    else:
        mod_iter = []

    for mod_entry in mod_iter:
        if not isinstance(mod_entry, dict):
            continue
        mod_name = str(mod_entry.get("module", ""))
        layer = str(mod_entry.get("layer", data.get("architecture_layer", "")))
        ax_map = mod_entry.get("axiom_dependencies") or {}
        rel_in_lean = source_paths.get(mod_name, "") or str(mod_entry.get("file", ""))
        expected_sha = str(source_sha.get(mod_name, ""))
        full_src = (lean_base / rel_in_lean) if rel_in_lean else None
        if strict_sha and full_src is not None and expected_sha:
            if not full_src.is_file():
                continue
            live_sha = hashlib.sha256(full_src.read_bytes()).hexdigest()
            if live_sha != expected_sha:
                continue
        src_rel = full_src.relative_to(repo_root).as_posix() if (full_src and full_src.is_file()) else ""
        top_ax_map = data.get("axiom_dependencies") or {}
        raw_decls = mod_entry.get("declarations")
        for d in (raw_decls if isinstance(raw_decls, list) else []):
            if isinstance(d, dict):
                d_name = str(d.get("name", ""))
                d_kind = str(d.get("kind", "declaration"))
                d_inline_ax = d.get("axioms") if isinstance(d.get("axioms"), list) else (
                    d.get("axiom_dependencies") if isinstance(d.get("axiom_dependencies"), list) else []
                )
            else:
                d_name = str(d)
                d_kind = "declaration"
                d_inline_ax = []
            if not d_name:
                continue
            raw_axs: set[str] = set()
            for src_ax in (ax_map.get(d_name), top_ax_map.get(d_name), d_inline_ax):
                if isinstance(src_ax, list):
                    raw_axs.update(str(a) for a in src_ax if a)
            axs = tuple(sorted(raw_axs))
            index[d_name] = VerifiedAnchor(
                name=d_name,
                module=mod_name,
                kind=d_kind,
                layer=layer,
                axioms=axs,
                source_rel=src_rel,
                receipt_rel=receipt_rel,
                sha256=expected_sha,
            )


def collect_verified_anchor_index(
    repo_root: Path = ROOT,
    *,
    strict_sha: bool = True,
) -> dict[str, VerifiedAnchor]:
    """Return exact map `decl_name -> VerifiedAnchor` across all passed Lean receipts."""
    index: dict[str, VerifiedAnchor] = {}
    lean_base = repo_root / LEAN_REL

    # 1. Core Becoming receipt
    _ingest_receipt(repo_root, lean_base / "becoming/becoming-verification.json", lean_base, index, strict_sha=strict_sha)

    # 2. All periphery / Core-II receipts in periphery-manifest.json
    periph_manifest = lean_base / "periphery-manifest.json"
    if periph_manifest.is_file():
        pm = json.loads(periph_manifest.read_text(encoding="utf-8"))
        for entry in pm.get("modules", []):
            rp_rel = entry.get("receipt", "")
            if rp_rel:
                _ingest_receipt(repo_root, lean_base / rp_rel, lean_base, index, strict_sha=strict_sha)

    # 2b. Local HumanAICoLearning 0-axiom L1 receipt (Row ED1)
    _ingest_receipt(
        repo_root,
        lean_base / "human-ai-colearning/human-ai-colearning-verification.json",
        lean_base,
        index,
        strict_sha=strict_sha,
    )

    # 3. Local SharedGrammarCoordination 0-axiom receipt
    sgc_receipt = repo_root / "experiments/shared-grammar-coordination/lean-audit.json"
    sgc_src = repo_root / "experiments/shared-grammar-coordination/lean/Becoming/SharedGrammarCoordination.lean"
    if sgc_receipt.is_file() and sgc_src.is_file():
        sr = json.loads(sgc_receipt.read_text(encoding="utf-8"))
        live_sha = hashlib.sha256(sgc_src.read_bytes()).hexdigest()
        if sr.get("status") == "passed" and sr.get("with_axioms") == {} and (not strict_sha or sr.get("source_sha256") == live_sha):
            src_rel = sgc_src.relative_to(repo_root).as_posix()
            rec_rel = sgc_receipt.relative_to(repo_root).as_posix()
            for d in sr.get("declarations", []):
                if isinstance(d, str) and d:
                    index[d] = VerifiedAnchor(
                        name=d,
                        module="Becoming.SharedGrammarCoordination",
                        kind="declaration",
                        layer="L1-discrete-experiment",
                        axioms=(),
                        source_rel=src_rel,
                        receipt_rel=rec_rel,
                        sha256=live_sha,
                    )

    return index


def collect_verified_receipt_declarations(repo_root: Path = ROOT, *, strict_sha: bool = True) -> set[str]:
    """Backward-compatible set of exact verified declaration names."""
    return set(collect_verified_anchor_index(repo_root, strict_sha=strict_sha).keys())


def resolve_anchors_with_signatures(
    anchors: Iterable[str],
    repo_root: Path = ROOT,
    *,
    strict_sha: bool = True,
) -> tuple[dict[str, VerifiedAnchor], list[str]]:
    """Verify every anchor against passed receipts and attach live-extracted Lean signatures."""
    idx = collect_verified_anchor_index(repo_root, strict_sha=strict_sha)
    resolved: dict[str, VerifiedAnchor] = {}
    missing: list[str] = []
    source_cache: dict[str, str] = {}

    for name in anchors:
        base = idx.get(name)
        if base is None:
            missing.append(name)
            continue
        if base.source_rel:
            if base.source_rel not in source_cache:
                source_cache[base.source_rel] = (repo_root / base.source_rel).read_text(encoding="utf-8")
            ls, le, sig = extract_lean_signature(source_cache[base.source_rel], name)
            resolved[name] = VerifiedAnchor(
                name=base.name,
                module=base.module,
                kind=base.kind,
                layer=base.layer,
                axioms=base.axioms,
                source_rel=base.source_rel,
                receipt_rel=base.receipt_rel,
                sha256=base.sha256,
                line_start=ls,
                line_end=le,
                signature=sig,
            )
        else:
            resolved[name] = base
    return resolved, missing
