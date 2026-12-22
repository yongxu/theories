#!/usr/bin/env python3
"""Cross-kernel shared-vector parity harness: Rust WenLiLaw ↔ daoli-kernel-v2 ↔ Lean XingUnifiedMeta.

Stdlib-only, `python3 -B -O` safe.

1. Runs `cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-referee --example xing_shared_vectors`
   to emit the neutral AST shared vector JSON + exact Rust `WenLiLaw` & `daoli-wen-referee` verdicts.
2. Pipes that exact JSON file into:
   `cd formal && ./lakew env lean --run ../wen/bridges/general/parity/xing_parity_runner.lean <tmp.json>`
   to execute `Dao.Core.WenSemantics.XingUnifiedMeta` (`uInferFuel` / `uConvFuel` / `uWhnfFuel`, plus the runner's own boolean positivity check).
3. Compares verdicts on every vector (the referee only on vectors `WenLiLaw` accepts):
   - `rust_wen_li.accepted == lean.accepted` on ALL vectors.
   - For pure-`理` (`wall == 0`) accepted vectors: `rust_referee.checked == True` and `rust_referee.accepted == True`.
   - For non-`理` (`wall != 0`) accepted vectors: `rust_referee.checked == True` and `rust_referee.accepted == False`.
4. With `--nanoda`, also invokes `~/.local/bin/nanoda_bin` (or `--nanoda-bin`, via `lean4export` + JSON config)
   to re-check the exported Lean proof objects of `Dao.Core.WenSemantics.XingUnifiedMeta` (zero axioms:
   `permitted_axioms=[]`). It runs none of the vectors and checks nothing about the Rust kernel.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

REPO_ROOT = Path(__file__).resolve().parents[2]
FORMAL_DIR = REPO_ROOT / "formal"
DEFAULT_NANODA = Path.home() / ".local" / "bin" / "nanoda_bin"
DEFAULT_LEAN4EXPORT = Path.home() / ".local" / "bin" / "lean4export"
NANODA_SUCCESS_RE = re.compile(r"Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors\b")


def _cargo_env() -> dict[str, str]:
    env = dict(os.environ)
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    path_parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    if cargo_bin not in path_parts:
        env["PATH"] = cargo_bin + (os.pathsep + env["PATH"] if env.get("PATH") else "")
    return env


def run_rust_vectors() -> tuple[str, dict]:
    cmd = [
        "cargo",
        "run",
        "--quiet",
        "--manifest-path",
        str(REPO_ROOT / "wen" / "Cargo.toml"),
        "-p",
        "daoli-wen-referee",
        "--example",
        "xing_shared_vectors",
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=_cargo_env(),
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"xing_shared_vectors failed (rc={proc.returncode}): {proc.stderr.strip()}"
        )
    data = json.loads(proc.stdout)
    return proc.stdout, data


def run_lean_runner(vector_json_path: Path) -> dict:
    cmd = [
        str(FORMAL_DIR / "lakew"),
        "env",
        "lean",
        "--run",
        str(REPO_ROOT / "wen" / "bridges" / "general" / "parity" / "xing_parity_runner.lean"),
        str(vector_json_path),
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(FORMAL_DIR),
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"xing_parity_runner.lean failed (rc={proc.returncode}):\n"
            f"stdout={proc.stdout.strip()}\nstderr={proc.stderr.strip()}"
        )
    return json.loads(proc.stdout)


def check_parity(rust_doc: dict, lean_doc: dict) -> dict:
    rust_vecs = rust_doc.get("vectors") or []
    lean_verdicts = {v["id"]: v for v in (lean_doc.get("verdicts") or [])}
    mismatches: list[dict] = []
    categories: dict[str, int] = {}
    pure_li_referee_agreed = 0
    non_li_referee_refused = 0
    negative_rejected = 0

    if len(rust_vecs) != len(lean_verdicts):
        mismatches.append(
            {
                "id": "<count>",
                "error": f"vector count mismatch: rust={len(rust_vecs)} lean={len(lean_verdicts)}",
            }
        )

    for rv in rust_vecs:
        vid = rv["id"]
        cat = rv["category"]
        categories[cat] = categories.get(cat, 0) + 1
        lv = lean_verdicts.get(vid)
        if lv is None:
            mismatches.append({"id": vid, "error": "missing lean verdict"})
            continue

        wl_ok = bool(rv["rust_wen_li"]["accepted"])
        ln_ok = bool(lv["accepted"])
        wall = int(rv["wall"])
        ref = rv["rust_referee"]

        if wl_ok != ln_ok:
            mismatches.append(
                {
                    "id": vid,
                    "error": f"WenLiLaw ({wl_ok}) != Lean XingUnifiedMeta ({ln_ok})",
                    "rust_error": rv["rust_wen_li"].get("error"),
                    "lean_reason": lv.get("reason"),
                }
            )
            continue

        if wl_ok:
            if wall == 0:
                if not ref.get("checked") or ref.get("accepted") is not True:
                    mismatches.append(
                        {
                            "id": vid,
                            "error": f"pure-LI accepted vector rejected/unchecked by daoli-kernel-v2 referee: {ref}",
                        }
                    )
                else:
                    pure_li_referee_agreed += 1
            else:
                if not ref.get("checked") or ref.get("accepted") is not False:
                    mismatches.append(
                        {
                            "id": vid,
                            "error": f"non-LI (wall={wall}) accepted vector was NOT refused by daoli-kernel-v2 referee: {ref}",
                        }
                    )
                else:
                    non_li_referee_refused += 1
        else:
            negative_rejected += 1

    return {
        "schema": "xing-lean-rust-parity-report/v1",
        "total": len(rust_vecs),
        "mismatches": len(mismatches),
        "pure_li_referee_agreed": pure_li_referee_agreed,
        "non_li_referee_refused": non_li_referee_refused,
        "rejected_in_both": negative_rejected,
        "categories": categories,
        "mismatch_details": mismatches,
    }


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


_LIST_DECLS_LEAN = """import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modName := Syntax.decodeNameLit ("`" ++ args[0]!) |>.get!
  let env ← importModules #[{ module := modName }] {}
  let modIdx := env.getModuleIdx? modName |>.get!
  let mut names : Array Name := #[]
  for (n, _) in env.constants do
    if env.getModuleIdxFor? n == some modIdx then
      if !n.isInternal && !n.toString.endsWith "._unsafe_rec" then
        names := names.push n
  for n in names.qsort (·.toString < ·.toString) do
    IO.println n
"""


def _inspect_export_axioms(ndjson_path: Path) -> list[str]:
    names: dict[int, str] = {0: ""}
    axioms: set[str] = set()
    with ndjson_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            obj = json.loads(line)
            if "in" in obj and isinstance(obj["in"], int):
                idx = obj["in"]
                if "str" in obj and isinstance(obj["str"], dict):
                    pre = names.get(obj["str"].get("pre", 0), "")
                    seg = str(obj["str"].get("str", ""))
                    names[idx] = f"{pre}.{seg}" if pre else seg
                elif "num" in obj and isinstance(obj["num"], dict):
                    pre = names.get(obj["num"].get("pre", 0), "")
                    ni = str(obj["num"].get("i", 0))
                    names[idx] = f"{pre}.{ni}" if pre else ni
            elif "axiom" in obj and isinstance(obj["axiom"], dict):
                axioms.add(names.get(obj["axiom"].get("name"), "<unknown>"))
    return sorted(axioms)


def run_nanoda_check(
    module: str,
    nanoda_bin: Path,
    lean4export_bin: Path,
    timeout_s: int = 300,
) -> dict:
    if not nanoda_bin.is_file():
        raise FileNotFoundError(f"nanoda_bin not found: {nanoda_bin}")
    if not lean4export_bin.is_file():
        raise FileNotFoundError(f"lean4export not found: {lean4export_bin}")

    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="xing_nanoda_") as tmpdir:
        tmp = Path(tmpdir)
        list_script = tmp / "list_decls.lean"
        list_script.write_text(_LIST_DECLS_LEAN, encoding="utf-8")
        list_proc = subprocess.run(
            [str(FORMAL_DIR / "lakew"), "env", "lean", "--run", str(list_script), module],
            cwd=str(FORMAL_DIR),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if list_proc.returncode != 0:
            raise RuntimeError(
                f"listing declarations for {module} failed (rc={list_proc.returncode}): "
                f"{list_proc.stderr.strip()}"
            )
        decls = [ln.strip() for ln in list_proc.stdout.splitlines() if ln.strip()]
        if not decls:
            raise RuntimeError(f"no owned declarations found in module {module}")

        ndjson_path = tmp / "export.ndjson"
        cfg_path = tmp / "nanoda.json"
        exp_cmd = [str(FORMAL_DIR / "lakew"), "env", str(lean4export_bin), module, "--", *decls]
        with ndjson_path.open("wb") as out_fh:
            exp_proc = subprocess.run(
                exp_cmd,
                cwd=str(FORMAL_DIR),
                stdout=out_fh,
                stderr=subprocess.PIPE,
                timeout=timeout_s,
                check=False,
            )
        if exp_proc.returncode != 0:
            err = exp_proc.stderr.decode("utf-8", errors="replace").strip()
            raise RuntimeError(f"lean4export {module} failed (rc={exp_proc.returncode}): {err}")

        export_sha = _sha256_file(ndjson_path)
        axioms_observed = _inspect_export_axioms(ndjson_path)
        cfg = {
            "export_file_path": str(ndjson_path),
            "use_stdin": False,
            "num_threads": 4,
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

        nan_proc = subprocess.run(
            [str(nanoda_bin), str(cfg_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        stdout_s = (nan_proc.stdout or "").strip()
        stderr_s = (nan_proc.stderr or "").strip()
        m = NANODA_SUCCESS_RE.search(stdout_s)
        checked_count = int(m.group(1)) if m else 0
        if nan_proc.returncode != 0 or checked_count <= 0 or axioms_observed:
            raise RuntimeError(
                f"nanoda_bin {module} failed (rc={nan_proc.returncode}, axioms={axioms_observed}): "
                f"stdout={stdout_s} stderr={stderr_s}"
            )
        return {
            "module": module,
            "owned_declarations_count": len(decls),
            "export_sha256": export_sha,
            "permitted_axioms": [],
            "axioms_observed": axioms_observed,
            "checked_declarations_count": checked_count,
            "elapsed_ms": elapsed_ms,
            "stdout_summary": stdout_s,
            "returncode": nan_proc.returncode,
        }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--nanoda",
        action="store_true",
        help="Also invoke nanoda_bin as a 4th independent kernel checker on XingUnifiedMeta",
    )
    parser.add_argument("--nanoda-bin", type=Path, default=DEFAULT_NANODA)
    parser.add_argument("--lean4export-bin", type=Path, default=DEFAULT_LEAN4EXPORT)
    parser.add_argument(
        "--module",
        default="Dao.Core.WenSemantics.XingUnifiedMeta",
        help="Module to check when --nanoda is passed",
    )
    args = parser.parse_args(argv)

    raw_rust, rust_doc = run_rust_vectors()
    with tempfile.NamedTemporaryFile("w", suffix=".json", encoding="utf-8", delete=False) as tf:
        tf.write(raw_rust)
        tmp_path = Path(tf.name)
    try:
        lean_doc = run_lean_runner(tmp_path)
    finally:
        try:
            tmp_path.unlink()
        except OSError:
            pass

    report = check_parity(rust_doc, lean_doc)
    if args.nanoda:
        report["nanoda"] = run_nanoda_check(
            args.module, args.nanoda_bin, args.lean4export_bin
        )

    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if report["mismatches"] == 0 and report["total"] >= 24 else 1


if __name__ == "__main__":
    sys.exit(main())
