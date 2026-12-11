#!/usr/bin/env python3
"""Standalone Clean-Root Cutover Verification Gate for Seeing the Way v1.0.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(ZERO bare ``assert`` statements, ZERO floating-point literals).

Default mode runs with ``EXACT_LEAN=0`` (no ``lake``/``lean`` subprocesses).
Pass ``--with-lean`` to additionally run ``lake build`` inside ``formal/``.
Pass ``--static-only`` to run root layout, .gitignore, frozen kernel SHA-256,
formal architecture, SitOp wire parity, Lean anchor registry, Markdown relative links,
zero-codename, and secrets gates without invoking Node/Cargo/unittest suites.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from typing import Any

FROZEN_KERNEL_BYTES: int = 178251
FROZEN_KERNEL_SHA256: str = (
    "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
)

REQUIRED_ROOT_ENTRIES: frozenset[str] = frozenset(
    {
        "README.md",
        "THEWAY.md",
        "wen",
        "mirror",
        "formal",
        "empirical",
        "docs",
        ".gitignore",
        ".gitattributes",
        ".github",
    }
)

OPTIONAL_ROOT_ENTRIES: frozenset[str] = frozenset(
    {
        ".git",
        "AGENTS.md",
        "Makefile",
    }
)

REQUIRED_GITIGNORE_RULES: tuple[str, ...] = (
    "/sources/12-claude-ai-chats/",
    "/sources/13-claude-memories/",
    "/sources/18-friend-conversations/",
    "experiments/guardian-anarchy/",
    ".lake/",
)

BANNED_CODENAME_RE: re.Pattern[str] = re.compile(
    r"\b("
    r"V1G0|V1P[1-4]|RTP[1-8]|DAO[1-3]|WENSITOP1|WENMF1|WENLIFOLD|AFP[1-3]|IT12[A-Z]|"
    r"HC-TRAIN(?:-\d+)?|OM[1-4]|LA4(?:\s+Stage\s+B)?|WENLI[1-5]|OMB[1-2]|"
    r"EX8-PARA(?:-v\d+)?|PRC[1-9]|"
    r"Op\s*1[67]|C1_he|619/139|M5\.3|SD8"
    r")\b"
)

CODENAME_CHECK_FILES: tuple[str, ...] = (
    "README.md",
    "THEWAY.md",
    "docs/README.md",
    "docs/LIVING-SEED.md",
    "docs/LIVING-SEED.zh.md",
    "mirror/README.md",
    "wen/web/README.md",
)

# Canonical public/entry docs under wen/ where EVERY broken relative link is a hard FAIL.
WEN_CANONICAL_ENTRY_DOCS: frozenset[str] = frozenset(
    {
        "wen/web/README.md",
        "wen/LANGUAGE.md",
    }
)

# Retired pre-cutover path prefixes (archived under git tag archive/v1-final).
RETIRED_ARCHIVE_PREFIXES: tuple[str, ...] = (
    "theories/",
    "_process/",
    "tools/",
    "experiments/",
    "drafts/",
    "daoli/",
    "sources/",
    "papers/",
    "palomar/",
    "worldbuilding/",
    "spec/",
    "wen/wen-core/",
    "wen/history/wen3-archive/wen-li/文理执核.wen",
    "README.zh.md",
    "AGENTS.md",
)

SECRET_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("private_key_block", re.compile(r"-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----")),
    ("aws_access_key", re.compile(r"\bAKIA[0-9A-Z]{16}\b")),
    ("github_pat", re.compile(r"\bgh[pousr]_[A-Za-z0-9]{30,}\b")),
    ("openai_sk", re.compile(r"\bsk-(?:proj-|live-)?[A-Za-z0-9]{24,}\b")),
    ("anthropic_key", re.compile(r"\bsk-ant-[A-Za-z0-9_-]{20,}\b")),
    ("google_api_key", re.compile(r"\bAIza[0-9A-Za-z_-]{35}\b")),
)

MD_LINK_RE: re.Pattern[str] = re.compile(r"\[[^\]]*\]\(([^)]+)\)")


def find_node() -> str | None:
    pinned = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
    if os.path.isfile(pinned) and os.access(pinned, os.X_OK):
        return pinned
    return shutil.which("node")


def find_cargo() -> str | None:
    found = shutil.which("cargo")
    if found:
        return found
    home_cargo = Path.home() / ".cargo" / "bin" / "cargo"
    if home_cargo.is_file() and os.access(str(home_cargo), os.X_OK):
        return str(home_cargo)
    return None


def _exec_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout_s: int = 300,
) -> tuple[int, str, str]:
    merged_env = os.environ.copy() if env is None else dict(env)
    merged_env["PYTHONDONTWRITEBYTECODE"] = "1"
    if "EXACT_LEAN" not in merged_env:
        merged_env["EXACT_LEAN"] = "0"
    try:
        cp = subprocess.run(
            cmd,
            cwd=str(cwd),
            env=merged_env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except Exception as exc:
        return -1, "", f"{type(exc).__name__}: {exc}"
    return cp.returncode, cp.stdout, cp.stderr


def _tail(stdout: str, stderr: str, limit: int = 1200) -> str:
    combined = (stdout + "\n" + stderr).strip()
    if len(combined) > limit:
        return combined[-limit:]
    return combined


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout_s: int = 300,
) -> tuple[bool, int, str]:
    rc, stdout, stderr = _exec_cmd(cmd, cwd=cwd, env=env, timeout_s=timeout_s)
    return rc == 0, rc, _tail(stdout, stderr)


def run_cmd_json(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout_s: int = 300,
) -> tuple[int, Any | None, str | None, str]:
    """Run a command expected to emit JSON on stdout; returns (rc, data, parse_err, tail)."""
    rc, stdout, stderr = _exec_cmd(cmd, cwd=cwd, env=env, timeout_s=timeout_s)
    tail = _tail(stdout, stderr)
    stripped = stdout.strip()
    if not stripped:
        return rc, None, "empty_stdout", tail
    try:
        data = json.loads(stripped)
    except json.JSONDecodeError as exc:
        return rc, None, f"json_decode_error: {exc}", tail
    return rc, data, None, tail


def validate_demo_payload(
    rc: int,
    data: Any,
    parse_err: str | None,
    *,
    rebuilt_kernel_ok: bool = False,
) -> dict[str, Any]:
    errors: list[str] = []
    if rc != 0:
        errors.append(f"nonzero_rc:{rc}")
    if parse_err:
        errors.append(parse_err)
    if not isinstance(data, dict):
        errors.append("payload_not_object")
        return {"ok": False, "rc": rc, "errors": errors}

    total = data.get("total")
    passed = data.get("passed")
    failed = data.get("failed")
    engine = data.get("engine")
    wen_sitop_loaded = data.get("wen_sitop_loaded")
    kernel_sha = data.get("frozen_kernel_sha256")
    sha_ok = (
        (isinstance(kernel_sha, str) and len(kernel_sha) == 64)
        if rebuilt_kernel_ok
        else (kernel_sha == FROZEN_KERNEL_SHA256)
    )

    if data.get("ok") is not True:
        errors.append("demo_ok_not_true")
    if not isinstance(total, int) or isinstance(total, bool) or total < 26:
        errors.append(f"expected_total_ge_26_got:{total}")
    if not isinstance(passed, int) or isinstance(passed, bool) or passed != total:
        errors.append(f"expected_passed_eq_total_got:{passed}/{total}")
    if failed != 0:
        errors.append(f"expected_failed_0_got:{failed}")
    if engine != "wen-sitop":
        errors.append(f"expected_engine_wen_sitop_got:{engine}")
    if wen_sitop_loaded is not True:
        errors.append(f"wen_sitop_loaded_not_true:{wen_sitop_loaded}")
    if not sha_ok:
        errors.append("frozen_kernel_sha256_mismatch")

    return {
        "ok": len(errors) == 0,
        "rc": rc,
        "passed": passed,
        "total": total,
        "failed": failed,
        "engine": engine,
        "wen_sitop_loaded": wen_sitop_loaded,
        "frozen_kernel_sha256_match": sha_ok,
        "errors": errors,
    }


def validate_tamper_payload(
    rc: int,
    data: Any,
    parse_err: str | None,
    *,
    rebuilt_kernel_ok: bool = False,
) -> dict[str, Any]:
    errors: list[str] = []
    if rc != 0:
        errors.append(f"nonzero_rc:{rc}")
    if parse_err:
        errors.append(parse_err)
    if not isinstance(data, dict):
        errors.append("payload_not_object")
        return {"ok": False, "rc": rc, "errors": errors}

    total = data.get("total")
    rejected_count = data.get("rejected_count")
    engine = data.get("engine")
    kernel_sha = data.get("frozen_kernel_sha256")
    sha_ok = (
        (isinstance(kernel_sha, str) and len(kernel_sha) == 64)
        if rebuilt_kernel_ok
        else (kernel_sha == FROZEN_KERNEL_SHA256)
    )

    if data.get("ok") is not True:
        errors.append("tamper_ok_not_true")
    if not isinstance(total, int) or isinstance(total, bool) or total < 6:
        errors.append(f"expected_total_ge_6_got:{total}")
    if not isinstance(rejected_count, int) or isinstance(rejected_count, bool) or rejected_count != total:
        errors.append(f"expected_rejected_eq_total_got:{rejected_count}/{total}")
    if engine is not None and engine != "wen-sitop":
        errors.append(f"expected_engine_wen_sitop_got:{engine}")
    if not sha_ok:
        errors.append("frozen_kernel_sha256_mismatch")

    return {
        "ok": len(errors) == 0,
        "rc": rc,
        "rejected_count": rejected_count,
        "total": total,
        "engine": engine,
        "frozen_kernel_sha256_match": sha_ok,
        "errors": errors,
    }


def validate_mirror_golden_payload(rc: int, data: Any, parse_err: str | None) -> dict[str, Any]:
    errors: list[str] = []
    if rc != 0:
        errors.append(f"nonzero_rc:{rc}")
    if parse_err:
        errors.append(parse_err)
    if not isinstance(data, dict):
        errors.append("payload_not_object")
        return {"ok": False, "rc": rc, "errors": errors}

    passed = data.get("passed")
    checked = data.get("checked")
    failed = data.get("failed")
    parity_checked = data.get("wasm_parity_checked")
    parity_passed = data.get("wasm_parity_passed")
    wv = data.get("wasm_verifier")

    if data.get("available") is not True:
        errors.append("golden_available_not_true")
    if failed != 0:
        errors.append(f"expected_failed_0_got:{failed}")
    if not isinstance(passed, int) or isinstance(passed, bool) or passed < 7:
        errors.append(f"expected_passed_ge_7_got:{passed}")
    if not isinstance(wv, dict):
        errors.append("wasm_verifier_missing")
        wv_avail = False
        wv_zero_floats = False
        wv_engine = None
    else:
        wv_avail = wv.get("available") is True
        wv_zero_floats = wv.get("zero_floats") is True
        wv_engine = wv.get("engine")
        if not wv_avail:
            errors.append(f"wasm_verifier_unavailable:{wv.get('reason', 'unknown')}")
        if not wv_zero_floats:
            errors.append("wasm_verifier_zero_floats_not_true")
    if not isinstance(parity_checked, int) or isinstance(parity_checked, bool) or parity_checked < 7:
        errors.append(f"expected_wasm_parity_checked_ge_7_got:{parity_checked}")
    if not isinstance(parity_passed, int) or isinstance(parity_passed, bool) or parity_passed != parity_checked:
        errors.append(f"expected_wasm_parity_passed_eq_checked_got:{parity_passed}/{parity_checked}")

    return {
        "ok": len(errors) == 0,
        "rc": rc,
        "passed": passed,
        "checked": checked,
        "failed": failed,
        "wasm_available": wv_avail,
        "wasm_zero_floats": wv_zero_floats,
        "wasm_engine": wv_engine,
        "wasm_parity_passed": parity_passed,
        "wasm_parity_checked": parity_checked,
        "errors": errors,
    }


def check_root_entries(root: Path) -> dict[str, Any]:
    actual = {p.name for p in root.iterdir()}
    allowed = REQUIRED_ROOT_ENTRIES | OPTIONAL_ROOT_ENTRIES
    missing = sorted(REQUIRED_ROOT_ENTRIES - actual)
    unexpected = sorted(actual - allowed)
    ok = (len(missing) == 0) and (len(unexpected) == 0)
    return {
        "ok": ok,
        "missing": missing,
        "unexpected": unexpected,
        "present_count": len(actual),
    }


def check_gitignore(root: Path) -> dict[str, Any]:
    gi = root / ".gitignore"
    if not gi.is_file():
        return {"ok": False, "missing_rules": list(REQUIRED_GITIGNORE_RULES)}
    lines = {line.strip() for line in gi.read_text(encoding="utf-8").splitlines()}
    missing = [rule for rule in REQUIRED_GITIGNORE_RULES if rule not in lines]
    return {"ok": len(missing) == 0, "missing_rules": missing}


def check_frozen_kernel(root: Path, *, rebuilt_kernel_ok: bool = False) -> dict[str, Any]:
    kp = root / "wen" / "web" / "dist" / "daoli_kernel_wasm.wasm"
    if not kp.is_file():
        return {"ok": False, "error": f"missing {kp}"}
    raw = kp.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    wasm_magic = raw.startswith(b"\x00asm")
    if rebuilt_kernel_ok:
        ok = wasm_magic and len(raw) > 1000
    else:
        ok = wasm_magic and (len(raw) == FROZEN_KERNEL_BYTES) and (digest == FROZEN_KERNEL_SHA256)
    return {
        "ok": ok,
        "mode": "rebuilt_ci_wasm" if rebuilt_kernel_ok else "frozen_sha256_exact",
        "wasm_magic": wasm_magic,
        "bytes": len(raw),
        "expected_bytes": FROZEN_KERNEL_BYTES,
        "sha256": digest,
        "expected_sha256": FROZEN_KERNEL_SHA256,
    }


def _is_retired_archive_escape(root: Path, md: Path, resolved: Path) -> bool:
    """Return True if a link in an internal wen/ historical report points to a retired archive path."""
    root_resolved = root.resolve()
    try:
        rel_from_root = resolved.relative_to(root_resolved).as_posix()
    except ValueError:
        return False
    return any(
        rel_from_root == pref.rstrip("/") or rel_from_root.startswith(pref)
        for pref in RETIRED_ARCHIVE_PREFIXES
    )


def check_relative_links(root: Path) -> dict[str, Any]:
    """Verify relative Markdown links.

    - Canonical entry docs (README.md, THEWAY.md, all docs/**/*.md, all mirror/**/*.md,
      wen/web/README.md, wen/LANGUAGE.md): ANY broken relative link is a hard FAIL.
    - Internal historical engineering notes under wen/**/*.md: broken live intra-wen links
      are a hard FAIL; links pointing to retired pre-cutover archive paths (archived under
      git tag archive/v1-final, including retired wen/wen-core/) are surfaced as non-blocking
      advisory telemetry.
    """
    root = root.resolve()
    canonical_targets: list[Path] = []
    internal_wen_targets: list[Path] = []

    for name in ("README.md", "THEWAY.md"):
        p = root / name
        if p.is_file():
            canonical_targets.append(p)
    for sub in ("docs", "mirror", "formal"):
        base = root / sub
        if not base.is_dir():
            continue
        for md in sorted(base.rglob("*.md")):
            if ".lake" in md.parts or "target" in md.parts or "node_modules" in md.parts:
                continue
            canonical_targets.append(md)

    wen_base = root / "wen"
    if wen_base.is_dir():
        for md in sorted(wen_base.rglob("*.md")):
            if ".lake" in md.parts or "target" in md.parts or "node_modules" in md.parts:
                continue
            rel_posix = md.relative_to(root).as_posix()
            if rel_posix in WEN_CANONICAL_ENTRY_DOCS:
                canonical_targets.append(md)
            else:
                internal_wen_targets.append(md)

    broken: list[dict[str, str]] = []
    advisory_archive_links: list[dict[str, str]] = []
    links_checked = 0

    def scan_file(md: Path, *, allow_retired_escape: bool) -> None:
        nonlocal links_checked
        text = md.read_text(encoding="utf-8", errors="replace")
        in_fence = False
        for lineno, line in enumerate(text.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("```"):
                in_fence = not in_fence
                continue
            if in_fence:
                continue
            for m in MD_LINK_RE.finditer(line):
                raw_target = m.group(1).strip()
                if (
                    not raw_target
                    or raw_target.startswith(("#", "http://", "https://", "mailto:"))
                ):
                    continue
                path_part = raw_target.split("#", 1)[0].split("?", 1)[0]
                if path_part.startswith(("file:./", "file:../")):
                    path_part = path_part[5:]
                if not path_part:
                    continue
                links_checked += 1
                resolved = (md.parent / path_part).resolve()
                if not resolved.exists():
                    item = {
                        "file": md.relative_to(root).as_posix(),
                        "line": str(lineno),
                        "target": raw_target,
                    }
                    if allow_retired_escape and _is_retired_archive_escape(root, md, resolved):
                        advisory_archive_links.append(item)
                    else:
                        broken.append(item)

    for md in canonical_targets:
        scan_file(md, allow_retired_escape=False)
    for md in internal_wen_targets:
        scan_file(md, allow_retired_escape=True)

    return {
        "ok": len(broken) == 0,
        "canonical_files_checked": len(canonical_targets),
        "internal_wen_files_checked": len(internal_wen_targets),
        "links_checked": links_checked,
        "broken_count": len(broken),
        "broken": broken,
        "advisory_archive_links_count": len(advisory_archive_links),
        "advisory_archive_links": advisory_archive_links[:20],
    }


def check_banned_codenames(root: Path) -> dict[str, Any]:
    findings: list[dict[str, str]] = []
    checked = 0
    for rel in CODENAME_CHECK_FILES:
        p = root / rel
        if not p.is_file():
            continue
        checked += 1
        for lineno, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            for m in BANNED_CODENAME_RE.finditer(line):
                findings.append(
                    {"file": rel, "line": str(lineno), "token": m.group(0)}
                )
    return {
        "ok": len(findings) == 0,
        "files_checked": checked,
        "finding_count": len(findings),
        "findings": findings[:30],
    }


def check_secrets(root: Path) -> dict[str, Any]:
    cp = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z"],
        capture_output=True,
        check=False,
    )
    if cp.returncode == 0:
        rel_paths = [s.decode("utf-8", errors="ignore") for s in cp.stdout.split(b"\0") if s]
    else:
        rel_paths = [
            str(p.relative_to(root))
            for p in root.rglob("*")
            if p.is_file() and ".git" not in p.parts
        ]

    hits: list[dict[str, str]] = []
    scanned = 0
    for rel in rel_paths:
        p = root / rel
        if not p.is_file():
            continue
        if p.suffix.lower() in (".wasm", ".png", ".jpg", ".jpeg", ".gif", ".pdf", ".olean", ".ilean"):
            continue
        if p.name == "cutover_verify.py":
            continue
        try:
            raw = p.read_bytes()
        except OSError:
            continue
        if b"\x00" in raw[:4096]:
            continue
        scanned += 1
        txt = raw.decode("utf-8", errors="ignore")
        for kind, pat in SECRET_PATTERNS:
            for m in pat.finditer(txt):
                digest = hashlib.sha256(m.group(0).encode("utf-8")).hexdigest()[:16]
                hits.append({"file": rel, "kind": kind, "sha256_prefix": digest})
    return {
        "ok": len(hits) == 0,
        "files_scanned": scanned,
        "finding_count": len(hits),
        "findings": hits[:20],
    }


def check_bridges_ledger(root: Path) -> dict[str, Any]:
    """wen/spec/bridges_ledger.json against the committed files it was written from (no cargo, no
    lean): the export's sha256, every Dao source's sha256, every bridge's source file."""
    ledger_rel = "wen/spec/bridges_ledger.json"
    rerun = "rerun python3 -B -O wen/bridges/verify_bridges.py (then commit the ledger)"
    lp = root / ledger_rel
    if not lp.is_file():
        return {"ok": False, "error": f"missing {ledger_rel}"}
    try:
        ledger = json.loads(lp.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return {"ok": False, "error": f"cannot read {ledger_rel}: {exc}"}

    def digest(rel: str) -> str | None:
        p = root / rel
        return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None

    moved: list[str] = []
    export = ledger.get("export", {})
    export_rel = export.get("path", "wen/bridges/export/NativeCorpus.lean")
    export_sha = digest(export_rel)
    recorded = {export.get("sha256")} | {b.get("export_sha256") for b in ledger.get("bridges", [])}
    if export_sha is None:
        moved.append(f"{export_rel} is missing")
    elif recorded != {export_sha}:
        moved.append(f"{export_rel} moved: its sha256 differs from the ledger's")
    dao = dict(ledger.get("dao_sources_sha256", {}))
    for b in ledger.get("bridges", []):
        d = b.get("dao", {})
        if d.get("file") and d.get("source_sha256"):
            if dao.setdefault(d["file"], d["source_sha256"]) != d["source_sha256"]:
                moved.append(f"{d['file']}: the ledger records two different sha256")
    for rel, sha in sorted(dao.items()):
        now = digest(rel)
        if now is None:
            moved.append(f"{rel} is missing")
        elif now != sha:
            moved.append(f"{rel} moved: its sha256 differs from the ledger's")
    sources = [b.get("source", "") for b in ledger.get("bridges", [])]
    for rel in sources:
        if not rel or not (root / rel).is_file():
            moved.append(f"bridge source {rel or '(none recorded)'} is missing")
    return {
        "ok": len(moved) == 0,
        "bridges": len(sources),
        "dao_sources_checked": len(dao),
        "export_sha256": export_sha,
        "failures": moved,
        "hint": rerun if moved else "",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Standalone clean-root verification gate for Seeing the Way v1.0."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path.cwd(),
        help="Repository root to verify (default: current working directory).",
    )
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run only static layout, .gitignore, frozen kernel, formal arch, wire parity, anchor registry, links, codenames, and secrets checks.",
    )
    parser.add_argument(
        "--with-lean",
        action="store_true",
        help="Additionally run `lake build` inside formal/ (default skips Lean: EXACT_LEAN=0).",
    )
    parser.add_argument(
        "--with-cargo",
        action="store_true",
        help="Additionally run `cargo test` in wen/Cargo.toml.",
    )
    parser.add_argument(
        "--rebuilt-kernel-ok",
        action="store_true",
        help="For fresh CI source builds on Linux where daoli_kernel_wasm.wasm is rebuilt by rustc: verify WASM magic & non-empty binary rather than macOS frozen SHA-256.",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()

    gates: dict[str, Any] = {}
    gates["root_entries"] = check_root_entries(root)
    gates["gitignore_privacy_rules"] = check_gitignore(root)
    gates["frozen_kernel_sha256"] = check_frozen_kernel(root, rebuilt_kernel_ok=bool(args.rebuilt_kernel_ok))
    gates["relative_links"] = check_relative_links(root)
    gates["zero_banned_codenames"] = check_banned_codenames(root)
    gates["secrets"] = check_secrets(root)

    # Formal architecture & Lean Wire <-> SitOp JSON parity checks (pure Python, zero Lean procs)
    arch_script = root / "formal" / "scripts" / "check_architecture.py"
    if arch_script.is_file():
        ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(arch_script)], cwd=root)
        gates["formal_check_architecture"] = {"ok": ok, "rc": rc, "tail": tail}
    else:
        gates["formal_check_architecture"] = {"ok": False, "error": f"missing {arch_script}"}

    parity_script = root / "formal" / "scripts" / "verify_sitop_wire_parity.py"
    if parity_script.is_file():
        ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(parity_script)], cwd=root)
        passed_marker = "sitop-wire-parity: PASS" in tail
        gates["formal_sitop_wire_parity"] = {
            "ok": ok and passed_marker,
            "rc": rc,
            "pass_marker": passed_marker,
            "tail": tail,
        }
    else:
        gates["formal_sitop_wire_parity"] = {"ok": False, "error": f"missing {parity_script}"}

    # Gate 9: every Lean name cited by wen/ and docs/papers resolves (pure Python, zero Lean procs)
    anchor_script = root / "formal" / "scripts" / "check_anchor_registry.py"
    if anchor_script.is_file():
        ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(anchor_script), "--root", str(root)], cwd=root)
        passed_marker = "anchor-registry: PASS" in tail
        gates["anchor_registry"] = {"ok": ok and passed_marker, "rc": rc, "pass_marker": passed_marker, "tail": tail}
    else:
        gates["anchor_registry"] = {"ok": False, "error": f"missing {anchor_script}"}

    # Wen <-> Dao bridges: the ledger's sha256s against the committed export and Dao sources
    gates["wen_bridges_ledger"] = check_bridges_ledger(root)

    if not args.static_only:
        node_bin = find_node()
        if not node_bin:
            gates["node_runtime"] = {"ok": False, "error": "node executable not found"}
        else:
            # 1. stage2 == stage3 & wen-sitop.wasm (0 imports, 0 floats)
            ok, rc, tail = run_cmd(
                [sys.executable, "-B", "-O", str(root / "wen" / "history" / "wen3-archive" / "wen-sitop" / "verify_wen_sitop.py")],
                cwd=root,
            )
            gates["wen_sitop_bootstrap_and_abi"] = {"ok": ok, "rc": rc, "tail": tail}

            ok, rc, tail = run_cmd(
                [node_bin, "--no-maglev", str(root / "wen" / "tests" / "test_wen_sitop_wasm.mjs")],
                cwd=root,
            )
            gates["wen_sitop_wasm_suite"] = {"ok": ok, "rc": rc, "tail": tail}

            # 2. Unified CLI (26 golden + 6 tamper, JSON payload strictly parsed + test_sitop_cli)
            rc, data, perr, tail = run_cmd_json(
                [node_bin, "--no-maglev", str(root / "wen" / "scripts" / "sitop_cli.mjs"), "demo", "--engine", "wen-sitop", "--json"],
                cwd=root,
            )
            demo_res = validate_demo_payload(rc, data, perr, rebuilt_kernel_ok=bool(args.rebuilt_kernel_ok))
            if not demo_res["ok"]:
                demo_res["tail"] = tail
            gates["wen_sitop_cli_demo"] = demo_res

            rc, data, perr, tail = run_cmd_json(
                [node_bin, "--no-maglev", str(root / "wen" / "scripts" / "sitop_cli.mjs"), "tamper-check", "--engine", "wen-sitop", "--json"],
                cwd=root,
            )
            tamper_res = validate_tamper_payload(rc, data, perr, rebuilt_kernel_ok=bool(args.rebuilt_kernel_ok))
            if not tamper_res["ok"]:
                tamper_res["tail"] = tail
            gates["wen_sitop_cli_tamper"] = tamper_res

            ok, rc, tail = run_cmd(
                [node_bin, "--no-maglev", str(root / "wen" / "tests" / "test_sitop_cli.mjs")],
                cwd=root,
            )
            gates["wen_sitop_cli_suite"] = {"ok": ok, "rc": rc, "tail": tail}

            # 3. 5/5 Web IDE E2E suites
            for suite in (
                "test_web_ide_living_v1.mjs",
                "test_web_ide_v1.mjs",
                "test_web_ide_v2.mjs",
                "test_web_ide_wen3.mjs",
                "test_web_ide_wenli_abduce.mjs",
            ):
                ok, rc, tail = run_cmd(
                    [node_bin, "--no-maglev", str(root / "wen" / "tests" / suite)],
                    cwd=root,
                )
                gates[f"wen_web_{suite}"] = {"ok": ok, "rc": rc, "tail": tail}

        # 4. Open Mirror unit tests + 7/7 live wen-sitop.wasm parity (no silent fallback!) + PATH="" stdlib fallback
        ok, rc, tail = run_cmd(
            [sys.executable, "-B", "-O", "-m", "unittest", "discover", "-s", "mirror/tests", "-p", "test_*.py", "-v"],
            cwd=root,
        )
        gates["mirror_unittest_suite"] = {"ok": ok, "rc": rc, "tail": tail}

        mirror_wasm_env = os.environ.copy()
        if node_bin:
            node_dir = os.path.dirname(node_bin)
            old_path = mirror_wasm_env.get("PATH", "")
            mirror_wasm_env["PATH"] = f"{node_dir}{os.pathsep}{old_path}" if old_path else node_dir
        rc, data, perr, tail = run_cmd_json(
            [sys.executable, "-B", "-O", "-m", "mirror", "verify-golden", "--wasm", "--json"],
            cwd=root,
            env=mirror_wasm_env,
        )
        mirror_res = validate_mirror_golden_payload(rc, data, perr)
        if not mirror_res["ok"]:
            mirror_res["tail"] = tail
        gates["mirror_verify_golden_wasm"] = mirror_res

        empty_path_env = {
            "PATH": "",
            "HOME": os.environ.get("HOME", ""),
            "PYTHONDONTWRITEBYTECODE": "1",
            "EXACT_LEAN": "0",
        }
        ok, rc, tail = run_cmd(
            [sys.executable, "-B", "-O", "-m", "mirror", "demo", "--mode", "compact"],
            cwd=root,
            env=empty_path_env,
        )
        gates["mirror_stdlib_empty_path_fallback"] = {"ok": ok, "rc": rc, "tail": tail}

    if args.with_cargo:
        cargo_bin = find_cargo()
        if not cargo_bin:
            gates["cargo_test_daoli_cgg_default"] = {
                "ok": False,
                "rc": -1,
                "tail": "cargo executable not found in PATH or ~/.cargo/bin",
            }
        else:
            cargo_env = os.environ.copy()
            cargo_dir = os.path.dirname(cargo_bin)
            old_path = cargo_env.get("PATH", "")
            cargo_env["PATH"] = f"{cargo_dir}{os.pathsep}{old_path}" if old_path else cargo_dir
            ok, rc, tail = run_cmd(
                [cargo_bin, "test", "--manifest-path", str(root / "wen" / "Cargo.toml"), "-p", "daoli-cgg"],
                cwd=root,
                env=cargo_env,
                timeout_s=600,
            )
            gates["cargo_test_daoli_cgg_default"] = {"ok": ok, "rc": rc, "tail": tail}

    if args.with_lean:
        lean_env = os.environ.copy()
        lean_env["EXACT_LEAN"] = "1"
        ok, rc, tail = run_cmd(
            ["lake", "build"],
            cwd=root / "formal",
            env=lean_env,
            timeout_s=900,
        )
        gates["formal_lake_build"] = {"ok": ok, "rc": rc, "tail": tail}

    failed = [name for name, res in gates.items() if not res.get("ok")]
    report = {
        "overall_ok": len(failed) == 0,
        "root": str(root),
        "mode": "static_only" if args.static_only else ("full_with_lean" if args.with_lean else "full_exact_lean_0"),
        "gates_passed": len(gates) - len(failed),
        "gates_total": len(gates),
        "failed_gates": failed,
        "firewalls": {
            "fw1": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "fw2": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        },
        "gates": gates,
    }
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0 if len(failed) == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
