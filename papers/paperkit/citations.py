"""Unified citation schema adapters and receipt/source verification engine (`-B -O`-safe)."""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

from . import lean, receipts


@dataclass(frozen=True)
class Anchor:
    cite_id: str
    full_name: str
    kind: str
    file: str
    line: int
    axioms: tuple[str, ...]
    header: str | None = None
    receipt: str | None = None
    module: str | None = None
    external: bool = False


def from_manifest_v1(manifest: dict[str, Any]) -> list[Anchor]:
    """Adapter for Papers 1-5 (`citation_manifest_v1`: `lean_theorems`)."""
    out: list[Anchor] = []
    for e in manifest.get("lean_theorems", []):
        if e.get("status") != "main":
            continue
        out.append(
            Anchor(
                cite_id=str(e["id"]),
                full_name=str(e["id"]),
                kind=str(e.get("kind", "theorem")),
                file=str(e["file"]),
                line=int(e["line"]),
                axioms=tuple(sorted(str(a) for a in e.get("axiom_profile", []))),
                header=None,
                receipt=e.get("receipt"),
                module=e.get("module"),
                external=False,
            )
        )
    return out


def from_manifest_v2(manifest: dict[str, Any]) -> list[Anchor]:
    """Adapter for Paper 6 (`declarations` + `external_anchors` + `generated_from_receipt`)."""
    rec_path = (manifest.get("generated_from_receipt") or {}).get("path")
    out: list[Anchor] = []
    for d in manifest.get("declarations", []):
        qid = str(d["qualified_id"])
        out.append(
            Anchor(
                cite_id=qid,
                full_name=qid,
                kind=str(d.get("kind", "theorem")),
                file=str(d["file"]),
                line=int(d["line"]),
                axioms=tuple(sorted(str(a) for a in d.get("axioms", []))),
                header=None,
                receipt=rec_path,
                module=d.get("module"),
                external=False,
            )
        )
    for ext in manifest.get("external_anchors", []):
        qid = str(ext["qualified_id"])
        out.append(
            Anchor(
                cite_id=qid,
                full_name=qid,
                kind=str(ext.get("kind", "def")),
                file=str(ext["file"]),
                line=int(ext["line"]),
                axioms=(),
                header=None,
                receipt=None,
                module=None,
                external=True,
            )
        )
    return out


def from_paper7_list(entries: list[dict[str, Any]]) -> list[Anchor]:
    """Adapter for Paper 7 (`paper7_citations_json` top-level list)."""
    out: list[Anchor] = []
    for e in entries:
        out.append(
            Anchor(
                cite_id=str(e["audit_id"]),
                full_name=str(e["declaration"]),
                kind=str(e.get("kind", "theorem")),
                file=str(e["file"]),
                line=int(e["line"]),
                axioms=tuple(sorted(str(a) for a in e.get("axioms", []))),
                header=e.get("header_signature"),
                receipt=e.get("receipt"),
                module=None,
                external=False,
            )
        )
    return out


def from_entries(manifest: dict[str, Any]) -> list[Anchor]:
    """Adapter for Paper 8 (`entries` list)."""
    default_receipt = manifest.get("receipt")
    out: list[Anchor] = []
    for e in manifest.get("entries", []):
        out.append(
            Anchor(
                cite_id=str(e["id"]),
                full_name=str(e["name"]),
                kind=str(e.get("kind", "theorem")),
                file=str(e["file"]),
                line=int(e["line"]),
                axioms=tuple(sorted(str(a) for a in e.get("axioms", []))),
                header=e.get("header_signature"),
                receipt=e.get("receipt") or default_receipt,
                module=e.get("module"),
                external=False,
            )
        )
    return out


def from_anchors(manifest: dict[str, Any]) -> list[Anchor]:
    """Adapter for Papers 9, 10, 11, 13, 14, 15, 16 (`anchors` list)."""
    default_receipt = manifest.get("receipt_file")
    receipts_map = manifest.get("receipts") or manifest.get("lean_receipts") or {}
    out: list[Anchor] = []
    for a in manifest.get("anchors", []):
        rrel = a.get("receipt_file") or a.get("receipt") or default_receipt
        if not rrel:
            pkg = a.get("package") or a.get("receipt_key")
            if pkg and isinstance(receipts_map.get(pkg), dict):
                rrel = receipts_map[pkg].get("receipt_file") or receipts_map[pkg].get("path")
        out.append(
            Anchor(
                cite_id=str(a["id"]),
                full_name=str(a["full_name"]),
                kind=str(a.get("kind", "theorem")),
                file=str(a["file"]),
                line=int(a["line"]),
                axioms=tuple(sorted(str(x) for x in a.get("axioms", []))),
                header=a.get("header_signature"),
                receipt=rrel,
                module=a.get("module"),
                external=False,
            )
        )
    return out


def from_anchors_v12(manifest: dict[str, Any]) -> list[Anchor]:
    """Adapter for Paper 12 (`anchors` with `source_header`)."""
    default_receipt = manifest.get("receipt_file")
    out: list[Anchor] = []
    for a in manifest.get("anchors", []):
        out.append(
            Anchor(
                cite_id=str(a["id"]),
                full_name=str(a["full_name"]),
                kind=str(a.get("kind", "theorem")),
                file=str(a["file"]),
                line=int(a["line"]),
                axioms=tuple(sorted(str(x) for x in a.get("axioms", []))),
                header=a.get("source_header"),
                receipt=a.get("receipt_file") or default_receipt,
                module=a.get("module"),
                external=False,
            )
        )
    return out


def _resolve_source_path(rel_file: str, repo_root: Path, lean_root: Path) -> Path:
    cand_repo = repo_root / rel_file
    if cand_repo.is_file():
        return cand_repo
    cand_lean = lean_root / rel_file
    if cand_lean.is_file():
        return cand_lean
    return cand_repo


def verify_anchors(
    anchors: list[Anchor],
    *,
    gate_mode: bool,
    repo_root: Path,
    lean_root: Path,
    label: str = "citations",
    receipt_cache: dict[str, dict[str, tuple[str, list[str]]]] | None = None,
    file_cache: dict[str, list[str]] | None = None,
    checked_clean_files: set[str] | None = None,
) -> dict[str, Any]:
    """Verify a list of `Anchor` entries against receipts and live `.lean` sources."""
    rcache = receipt_cache if receipt_cache is not None else {}
    fcache = file_cache if file_cache is not None else {}
    clean_seen = checked_clean_files if checked_clean_files is not None else set()
    errors: list[str] = []
    notices: list[str] = []
    verified = 0
    line_shifts = 0

    for a in anchors:
        if not a.external:
            if not a.receipt:
                errors.append(f"[{label}] {a.full_name} missing receipt path")
                continue
            if a.receipt not in rcache:
                _data, dmap = receipts.load_receipt(
                    a.receipt,
                    repo_root=repo_root,
                    lean_root=lean_root,
                    errors=errors,
                    label=label,
                )
                if dmap is None:
                    continue
                rcache[a.receipt] = dmap
            dmap = rcache[a.receipt]
            got = dmap.get(a.full_name)
            if got is None:
                errors.append(f"[{label}] {a.full_name} missing from receipt {a.receipt}")
                continue
            got_kind, got_axioms = got
            if got_kind != a.kind:
                errors.append(
                    f"[{label}] {a.full_name} kind mismatch: got={got_kind!r}, expected={a.kind!r}"
                )
                continue
            exp_axioms = list(a.axioms)
            if gate_mode:
                extra_ax = set(got_axioms) - set(exp_axioms)
                if extra_ax:
                    errors.append(
                        f"[{label}] {a.full_name} axiom regression: got={got_axioms}, expected<={exp_axioms}"
                    )
                    continue
            elif got_axioms != exp_axioms:
                errors.append(
                    f"[{label}] {a.full_name} axiom mismatch: got={got_axioms}, expected={exp_axioms}"
                )
                continue

        fpath = _resolve_source_path(a.file, repo_root, lean_root)
        if not fpath.is_file():
            errors.append(f"[{label}] Missing Lean file {a.file} (for {a.full_name})")
            continue
        cache_key = str(fpath.resolve())
        if cache_key not in fcache:
            raw = fpath.read_text(encoding="utf-8")
            fcache[cache_key] = raw.splitlines()
            if cache_key not in clean_seen:
                clean_seen.add(cache_key)
                stripped = lean.mask(raw, mask_strings=True)
                m_bad = lean.FORBIDDEN_TOKENS_RE.search(stripped)
                if m_bad:
                    bad_ln = stripped[: m_bad.start()].count("\n") + 1
                    errors.append(
                        f"[{label}] Forbidden token `{m_bad.group(1)}` in {a.file}:{bad_ln}"
                    )

        lines = fcache[cache_key]
        at_line, found_lines = lean.find_decl(lines, a.kind, a.full_name, a.line)
        if not at_line:
            if not found_lines:
                errors.append(
                    f"[{label}] Declaration {a.full_name} ({a.kind}) not found in {a.file}"
                )
                continue
            if not gate_mode:
                errors.append(
                    f"[{label}] Line shift for {a.full_name} in {a.file}: manifest={a.line}, disk={found_lines}"
                )
                continue
            line_shifts += 1
        verified += 1

    if line_shifts > 0:
        notices.append(
            f"[{label}] {line_shifts} declaration(s) have harmless line-number shifts on disk (receipts/axioms/names intact)"
        )
    return {
        "status": "passed" if not errors else "failed",
        "citations_verified": verified,
        "total": len(anchors),
        "line_shifts": line_shifts,
        "notices": notices,
        "errors": errors,
    }


def verify_manifest_v2(
    manifest_rel: str,
    label: str,
    gate_mode: bool,
    *,
    repo_root: Path,
    lean_root: Path,
    receipt_cache: dict[str, dict[str, tuple[str, list[str]]]],
    file_cache: dict[str, list[str]],
    checked_clean_files: set[str],
    errors: list[str],
    notices: list[str],
) -> tuple[int, int]:
    """Verify Paper 6 (`citation_manifest_v2`: `declarations` + `external_anchors` + `generated_from_receipt`)."""
    mpath = repo_root / manifest_rel
    if not mpath.is_file():
        errors.append(f"[{label}] Missing manifest: {manifest_rel}")
        return 0, 0
    manifest = json.loads(mpath.read_text(encoding="utf-8"))
    anchors = from_manifest_v2(manifest)
    res = verify_anchors(
        anchors,
        gate_mode=gate_mode,
        repo_root=repo_root,
        lean_root=lean_root,
        label=label,
        receipt_cache=receipt_cache,
        file_cache=file_cache,
        checked_clean_files=checked_clean_files,
    )
    errors.extend(res["errors"])
    notices.extend(res["notices"])
    return int(res["citations_verified"]), int(res["total"])
