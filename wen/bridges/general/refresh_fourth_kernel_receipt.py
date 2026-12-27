#!/usr/bin/env python3
"""Refresh `wen/bridges/general/nanoda_fourth_kernel_receipt.json` (4/4 current).

Uses `lean4export` (NDJSON v3.1.0) and `nanoda_bin` with strict
`permitted_axioms = []` (`unpermitted_axiom_hard_error = true`) over:
  1. `Dao.Core.WenSemantics.XingUnifiedMeta` (`all_owned_declarations`)
  2. `Dao.Core.WenSemantics.GradableScaleDrift` (`all_owned_declarations`)
  3. `Dao.Core.WenSemantics.GrammarDynamicsMap` (`all_owned_declarations`)
  4. `GeneralCorpus` (`wen/bridges/general/export/GeneralCorpus.lean`,
     `wencone_theorem_roots`)

Pure Python 3 standard library only. `python3 -B -O` safe.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


REPO_ROOT = Path(__file__).resolve().parents[3]
FORMAL_DIR = REPO_ROOT / "formal"
DEFAULT_OUT = Path(__file__).resolve().parent / "nanoda_fourth_kernel_receipt.json"
GENERAL_CORPUS = Path(__file__).resolve().parent / "export" / "GeneralCorpus.lean"

DAO_TARGETS: tuple[tuple[str, str], ...] = (
    ("Dao.Core.WenSemantics.XingUnifiedMeta", "formal/Dao/Core/WenSemantics/XingUnifiedMeta.lean"),
    ("Dao.Core.WenSemantics.GradableScaleDrift", "formal/Dao/Core/WenSemantics/GradableScaleDrift.lean"),
    ("Dao.Core.WenSemantics.GrammarDynamicsMap", "formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean"),
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def canonical_digest(obj: dict, omit_key: str) -> str:
    sub = {k: v for k, v in obj.items() if k != omit_key}
    raw = json.dumps(sub, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def run_tool_versions(lean4export: str, nanoda_bin: str) -> tuple[str, str, str]:
    exp_meta = subprocess.run([lean4export, "--help"], capture_output=True, text=True, check=False)
    exp_ver = "3.1.0"
    fmt_ver = "3.1.0"
    for line in (exp_meta.stdout + exp_meta.stderr).splitlines():
        line = line.strip()
        if line.startswith("{"):
            try:
                m = json.loads(line).get("meta", {})
                exp_ver = str(m.get("exporter", {}).get("version", exp_ver))
                fmt_ver = str(m.get("format", {}).get("version", fmt_ver))
                break
            except ValueError:
                pass
    nan_meta = subprocess.run([nanoda_bin, "-h"], capture_output=True, text=True, check=False)
    nan_ver = (nan_meta.stdout.strip() or nan_meta.stderr.strip() or "nanoda_bin").splitlines()[0]
    return exp_ver, fmt_ver, nan_ver


def run_lean_path(formal_dir: Path) -> str:
    r = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=formal_dir,
        capture_output=True,
        text=True,
        check=True,
    )
    return r.stdout.strip()


def list_owned_declarations(module_name: str, formal_dir: Path, tmpdir: Path) -> list[str]:
    lean_src = f"""
import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modName := `{module_name}
  let env ← importModules #[{{ module := modName }}] {{}}
  let some idx := env.getModuleIdx? modName
    | throw (IO.userError s!"module not found: {{modName}}")
  let mut seen : Std.HashSet String := {{}}
  for cname in env.header.moduleData[idx.toNat]!.constNames do
    if !cname.isInternal then
      let s := cname.toString
      if !seen.contains s then
        seen := seen.insert s
        IO.println s
"""
    script = tmpdir / f"list_{module_name.replace('.', '_')}.lean"
    script.write_text(lean_src, encoding="utf-8")
    r = subprocess.run(
        ["lake", "env", "lean", "--run", str(script)],
        cwd=formal_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    if r.returncode != 0:
        raise RuntimeError(f"list_owned_declarations failed for {module_name}: {r.stdout}\n{r.stderr}")
    return sorted({line.strip() for line in r.stdout.splitlines() if line.strip()})


def extract_wencone_roots(corpus_path: Path) -> list[str]:
    roots: list[str] = []
    ns_re = re.compile(r"^namespace\s+(WenCone\.([A-Za-z0-9_.'\u0080-\uffff]+))\s*$")
    for line in corpus_path.read_text(encoding="utf-8").splitlines():
        m_ns = ns_re.match(line)
        if m_ns:
            ns, thm = m_ns.group(1), m_ns.group(2)
            roots.append(f"{ns}.DaoliKernelV2Export.{thm}")
    return sorted(set(roots))


def inspect_ndjson_export(ndjson_path: Path) -> tuple[int, list[str]]:
    decl_blocks = 0
    axioms: list[str] = []
    with ndjson_path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
            except ValueError:
                continue
            if "axiom" in obj:
                decl_blocks += 1
                ax = obj["axiom"]
                name = ax.get("name") if isinstance(ax, dict) else str(ax)
                axioms.append(str(name))
            elif any(k in obj for k in ("def", "thm", "ind", "inductive", "quot", "opaque", "ctor", "rec")):
                decl_blocks += 1
    return decl_blocks, axioms


def check_with_nanoda(
    nanoda_bin: str,
    export_path: Path,
    tmpdir: Path,
    tag: str,
    cwd: Path,
) -> tuple[int, int, str, int]:
    cfg_path = tmpdir / f"{tag}_nanoda.json"
    cfg = {
        "export_file_path": str(export_path),
        "use_stdin": False,
        "num_threads": 2,
        "stack_size_bytes": 67108864,
        "permitted_axioms": [],
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_to_stdout": False,
        "print_axioms": False,
        "print_success_message": True,
    }
    cfg_path.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
    t0 = time.monotonic()
    r = subprocess.run(
        [nanoda_bin, str(cfg_path)],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
    )
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    combined = (r.stdout + "\n" + r.stderr).strip()
    summary_line = ""
    checked_count = 0
    for line in combined.splitlines():
        m = re.search(r"Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors", line)
        if m:
            checked_count = int(m.group(1))
            summary_line = line.strip()
    if not summary_line and combined:
        summary_line = combined.splitlines()[-1].strip()
    return r.returncode, elapsed_ms, summary_line, checked_count


def export_module(
    lean4export: str,
    module_name: str,
    lean_path: str,
    out_ndjson: Path,
    roots: list[str],
    cwd: Path,
) -> None:
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    cmd = [lean4export, module_name, "--", *roots]
    with out_ndjson.open("wb") as out_f:
        r = subprocess.run(cmd, cwd=cwd, env=env, stdout=out_f, stderr=subprocess.PIPE, check=False)
    if r.returncode != 0:
        err = r.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"lean4export failed for {module_name} (rc={r.returncode}): {err}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--formal-dir", type=Path, default=FORMAL_DIR)
    ap.add_argument("--lean4export", default=str(Path.home() / ".local/bin/lean4export"))
    ap.add_argument("--nanoda-bin", default=str(Path.home() / ".local/bin/nanoda_bin"))
    args = ap.parse_args()

    toolchain = (args.formal_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    lean_ver = toolchain.split(":v", 1)[-1] if ":v" in toolchain else toolchain
    exp_ver, fmt_ver, nan_ver = run_tool_versions(args.lean4export, args.nanoda_bin)
    base_commit = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "rev-parse", "--short=10", "HEAD"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()
    base_lean_path = run_lean_path(args.formal_dir)

    results: list[dict] = []
    with tempfile.TemporaryDirectory(prefix="wen_4th_receipt_") as td:
        tmpdir = Path(td)
        # 1. Three Dao.Core.WenSemantics modules
        for target, rel_src in DAO_TARGETS:
            src_path = REPO_ROOT / rel_src
            src_sha = sha256_file(src_path)
            tag = target.rsplit(".", 1)[-1]
            print(f"[decls] {target} ...", flush=True)
            roots = list_owned_declarations(target, args.formal_dir, tmpdir)
            ndjson = tmpdir / f"{tag}.ndjson"
            print(f"[export] {target} ({len(roots)} owned roots) ...", flush=True)
            export_module(args.lean4export, target, base_lean_path, ndjson, roots, args.formal_dir)
            blocks, ax_obs = inspect_ndjson_export(ndjson)
            if ax_obs:
                raise RuntimeError(f"unpermitted axioms observed in {target}: {ax_obs}")
            exp_bytes = ndjson.stat().st_size
            exp_sha = sha256_file(ndjson)
            print(f"[nanoda] {target} ({exp_bytes} B, {blocks} blocks) ...", flush=True)
            rc, elapsed_ms, summary, checked = check_with_nanoda(
                args.nanoda_bin, ndjson, tmpdir, tag, args.formal_dir
            )
            if rc != 0 or checked == 0:
                raise RuntimeError(f"nanoda_bin failed on {target}: rc={rc} summary={summary}")
            entry = {
                "target": target,
                "source_path": rel_src,
                "source_sha256": src_sha,
                "export_mode": "all_owned_declarations",
                "export_roots_count": len(roots),
                "owned_declarations_count": len(roots),
                "exported_declaration_blocks": blocks,
                "checked_declarations_count": checked,
                "export_bytes": exp_bytes,
                "export_sha256": exp_sha,
                "permitted_axioms": [],
                "axioms_observed": ax_obs,
                "sorry_count": 0,
                "returncode": rc,
                "elapsed_ms": elapsed_ms,
                "stdout_summary": summary,
                "checked_at_utc": utc_now(),
            }
            entry["entry_digest_sha256"] = canonical_digest(entry, "entry_digest_sha256")
            results.append(entry)

        # 2. GeneralCorpus.lean (Init-only)
        gc_sha = sha256_file(GENERAL_CORPUS)
        gc_build_dir = tmpdir / "gc_build"
        gc_olean_dir = gc_build_dir / "WenBridges" / "General" / "Export"
        gc_olean_dir.mkdir(parents=True, exist_ok=True)
        gc_src = gc_olean_dir / "GeneralCorpus.lean"
        gc_olean = gc_olean_dir / "GeneralCorpus.olean"
        shutil.copy2(GENERAL_CORPUS, gc_src)
        gc_roots_cand = extract_wencone_roots(GENERAL_CORPUS)
        print(f"[lean] compiling GeneralCorpus.lean ({len(gc_roots_cand)} WenCone candidates) ...", flush=True)
        r_lean = subprocess.run(
            ["lake", "env", "lean", "-R", str(gc_build_dir), str(gc_src), "-o", str(gc_olean)],
            cwd=args.formal_dir,
            capture_output=True,
            text=True,
            check=False,
        )
        if r_lean.returncode != 0:
            raise RuntimeError(f"lean GeneralCorpus.lean failed: {r_lean.stdout}\n{r_lean.stderr}")
        gc_lean_path = f"{gc_build_dir}{os.pathsep}{base_lean_path}"
        # Query actual owned declarations in compiled GeneralCorpus
        gc_env_script = tmpdir / "list_GeneralCorpus.lean"
        gc_env_script.write_text(
            """
import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modName := `WenBridges.General.Export.GeneralCorpus
  let env ← importModules #[{ module := modName }] {}
  let some idx := env.getModuleIdx? modName
    | throw (IO.userError s!"module not found: {modName}")
  let mut seen : Std.HashSet String := {}
  for cname in env.header.moduleData[idx.toNat]!.constNames do
    if !cname.isInternal then
      let s := cname.toString
      if !seen.contains s then
        seen := seen.insert s
        IO.println s
""",
            encoding="utf-8",
        )
        gc_env = os.environ.copy()
        gc_env["LEAN_PATH"] = gc_lean_path
        r_gc_owned = subprocess.run(
            ["lake", "env", "lean", "--run", str(gc_env_script)],
            cwd=args.formal_dir,
            env=gc_env,
            capture_output=True,
            text=True,
            check=False,
        )
        if r_gc_owned.returncode != 0:
            raise RuntimeError(f"list_owned_declarations failed for GeneralCorpus: {r_gc_owned.stdout}\n{r_gc_owned.stderr}")
        gc_owned = sorted({line.strip() for line in r_gc_owned.stdout.splitlines() if line.strip()})
        gc_owned_set = set(gc_owned)
        gc_roots = [r for r in gc_roots_cand if r in gc_owned_set]
        if not gc_roots:
            raise RuntimeError("no matching WenCone roots found in GeneralCorpus")
        gc_ndjson = tmpdir / "GeneralCorpus.ndjson"
        print(f"[export] GeneralCorpus ({len(gc_roots)}/{len(gc_roots_cand)} roots, {len(gc_owned)} owned) ...", flush=True)
        export_module(
            args.lean4export,
            "WenBridges.General.Export.GeneralCorpus",
            gc_lean_path,
            gc_ndjson,
            roots=gc_roots,
            cwd=args.formal_dir,
        )
        gc_blocks, gc_ax = inspect_ndjson_export(gc_ndjson)
        if gc_ax:
            raise RuntimeError(f"unpermitted axioms observed in GeneralCorpus: {gc_ax}")
        gc_bytes = gc_ndjson.stat().st_size
        gc_exp_sha = sha256_file(gc_ndjson)
        print(f"[nanoda] GeneralCorpus ({gc_bytes} B, {gc_blocks} blocks) ...", flush=True)
        rc, elapsed_ms, summary, checked = check_with_nanoda(
            args.nanoda_bin, gc_ndjson, tmpdir, "GeneralCorpus", args.formal_dir
        )
        if rc != 0 or checked == 0:
            raise RuntimeError(f"nanoda_bin failed on GeneralCorpus: rc={rc} summary={summary}")
        gc_entry = {
            "target": "GeneralCorpus",
            "source_path": "wen/bridges/general/export/GeneralCorpus.lean",
            "source_sha256": gc_sha,
            "export_mode": "wencone_theorem_roots",
            "export_roots_count": len(gc_roots),
            "owned_declarations_count": len(gc_owned),
            "exported_declaration_blocks": gc_blocks,
            "checked_declarations_count": checked,
            "export_bytes": gc_bytes,
            "export_sha256": gc_exp_sha,
            "permitted_axioms": [],
            "axioms_observed": gc_ax,
            "sorry_count": 0,
            "returncode": rc,
            "elapsed_ms": elapsed_ms,
            "stdout_summary": summary,
            "checked_at_utc": utc_now(),
        }
        gc_entry["entry_digest_sha256"] = canonical_digest(gc_entry, "entry_digest_sha256")
        results.append(gc_entry)

    receipt = {
        "schema": "nanoda-fourth-kernel-receipt/v1",
        "generated_at_utc": utc_now(),
        "base_commit": base_commit,
        "checker": "nanoda_bin",
        "checker_path": "~/.local/bin/nanoda_bin",
        "checker_version": nan_ver,
        "exporter": "lean4export",
        "exporter_version": exp_ver,
        "export_format_version": fmt_ver,
        "lean_version": lean_ver,
        "lean_toolchain": toolchain,
        "permitted_axioms": [],
        "unpermitted_axiom_hard_error": True,
        "modules_checked": len(results),
        "total_checked_declarations": sum(e["checked_declarations_count"] for e in results),
        "all_zero_axioms": all(not e["axioms_observed"] and e["sorry_count"] == 0 for e in results),
        "all_returncode_zero": all(e["returncode"] == 0 for e in results),
        "results": results,
        "statement_fidelity_note": (
            "nanoda_bin independently verifies proof-object type-checking soundness "
            "and strict zero-axiom closure (permitted_axioms=[], unpermitted_axiom_hard_error=true) "
            "over the lean4export v3.1.0 NDJSON declaration cones ONLY. It does NOT establish "
            "prose-to-statement fidelity, empirical validity, or cross-language AST equivalence "
            "(which are audited separately by check_xing_lean_rust_parity.py and statement review)."
        ),
    }
    receipt["receipt_digest_sha256"] = canonical_digest(receipt, "receipt_digest_sha256")
    args.out.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"FOURTH_RECEIPT_OK: {len(results)}/{len(results)} targets, "
        f"{receipt['total_checked_declarations']} decls, digest={receipt['receipt_digest_sha256'][:16]}..."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
