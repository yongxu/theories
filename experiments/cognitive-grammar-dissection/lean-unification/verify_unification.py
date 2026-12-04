#!/usr/bin/env python3
"""Verify 0-axiom, Mathlib-free downward collapse in KernelUnification.lean.

Must run cleanly under `python3 -B -O` with ZERO `assert` statements.
Constructs `LEAN_PATH` strictly from Init-only `.olean` roots (explicitly
EXCLUDING Mathlib, Aesop, Qq, Batteries, ProofWidgets):
  - `experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean`
  - `experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/.lake/build/lib/lean`
  - `experiments/cognitive-grammar-alignment/lean/.lake/build/lib/lean`
  - `experiments/cognitive-grammar-dissection/lean/.lake/build/lib/lean`
  - `experiments/cognitive-grammar-dissection/lean-unification/build/lib/lean`
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[2]
MAIN_REPO_ROOT = Path("/Users/ren/theories")
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
LEAN_BIN = str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean")

FORBIDDEN = re.compile(
    r"(?<![\w'])\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)(?![\w'])"
    r"|#\s*(?:eval|print)(?![\w'])|\brun_cmd\b|\binitialize\b"
)

EXPECTED_FLAGSHIPS = (
    "KernelUnification.cgg2_kernel_roundtrip",
    "KernelUnification.kernel_cgg2_roundtrip",
    "KernelUnification.cgg1_kernel_roundtrip",
    "KernelUnification.kernel_cgg1_roundtrip",
    "KernelUnification.cgg1_cgg2_factor_through_kernel",
    "KernelUnification.cgg2_natAdd_eq_kernel_natOrderedScale",
    "KernelUnification.cgg2_natEq_aligned_kernel_natEqScale",
    "KernelUnification.cgg1_natAdd_aligned_kernel_natOrderedScale",
    "KernelUnification.cgg1_costFiber_pooled_le",
    "KernelUnification.cgg1_dpi_comp_from_kernel",
    "KernelUnification.cgg2_dpi_comp_from_kernel",
    "KernelUnification.crossed_contexts_from_kernel_enriched",
    "KernelUnification.field_add_is_cancellative_kernel_scale",
    "KernelUnification.cgg1_cgg3_stage_leftInv",
    "KernelUnification.cgg1_cgg3_stage_rightInv",
    "KernelUnification.cgg1_cgg3_lossless_aligned",
    "KernelUnification.cgg1_firewall2_from_kernel_modal",
    "KernelUnification.cgg2_firewall2_from_kernel_modal",
    "KernelUnification.cgg3_firewall2_from_kernel_modal",
    "KernelUnification.cgg3_machiavellian_via_kernel_modal",
    "KernelUnification.unified_substrate_synthesis",
)

STDIN_AUDIT = """import Lean
import KernelUnification
open Lean in
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames do
    IO.println ("IMPORT " ++ mod.toString)
  for (name, cinfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.getRoot == `KernelUnification do continue
    if cinfo.isUnsafe then
      throwError "unsafe kernel declaration: {name}"
    let axs ← collectAxioms name
    let isThm := cinfo matches .thmInfo _
    let row := Json.arr #[toJson mod.toString, toJson name.toString, toJson isThm,
      toJson (axs.map Name.toString)]
    IO.println ("DECL " ++ row.compress)
"""


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def build_clean_lean_path(extra_out: Path) -> list[Path]:
    # Strictly Init-only .olean paths (NO Mathlib/Aesop/Qq/Batteries).
    candidates = [
        extra_out,
        HERE.parent / "lean" / ".lake" / "build" / "lib" / "lean",
        MAIN_REPO_ROOT
        / "experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean",
        MAIN_REPO_ROOT
        / "experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/.lake/build/lib/lean",
        MAIN_REPO_ROOT
        / "experiments/cognitive-grammar-alignment/lean/.lake/build/lib/lean",
    ]
    return [p for p in candidates if p.exists()]


def strip_comments(source: str) -> str:
    pieces: list[str] = []
    i = 0
    depth = 0
    in_str = False
    while i < len(source):
        pair = source[i : i + 2]
        ch = source[i]
        if depth > 0:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    pieces.append("\n")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < len(source):
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if pair == "--":
            nl = source.find("\n", i)
            i = len(source) if nl == -1 else nl
            continue
        if pair == "/-":
            depth = 1
            i += 2
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        pieces.append(ch)
        i += 1
    return "".join(pieces)


def verify_unification(write_receipt: bool = False, run_tamper: bool = True) -> tuple[bool, dict[str, Any]]:
    errors: list[str] = []
    lean_src = HERE / "KernelUnification.lean"
    if not lean_src.exists():
        return False, {"status": "FAIL", "errors": [f"Missing {lean_src}"]}

    stripped = strip_comments(lean_src.read_text(encoding="utf-8"))
    bad = FORBIDDEN.search(stripped)
    if bad:
        errors.append(f"Forbidden token '{bad.group(0)}' in {lean_src.name}")

    build_lib = HERE / "build" / "lib" / "lean"
    build_lib.mkdir(parents=True, exist_ok=True)
    olean_out = build_lib / "KernelUnification.olean"
    ilean_out = build_lib / "KernelUnification.ilean"

    paths = build_clean_lean_path(build_lib)
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(str(p) for p in paths)

    decls: list[dict[str, Any]] = []
    imports: list[str] = []
    axiom_violations: list[dict[str, Any]] = []
    mathlib_leaks: list[str] = []

    if not errors:
        comp = subprocess.run(
            [LEAN_BIN, "-DwarningAsError=true", "-o", str(olean_out), "-i", str(ilean_out), str(lean_src)],
            cwd=HERE,
            env=env,
            capture_output=True,
            text=True,
        )
        if comp.returncode != 0:
            errors.append(f"Lean compile failed:\n{comp.stdout}\n{comp.stderr}")

    if not errors:
        aud = subprocess.run(
            [LEAN_BIN, "--stdin"],
            cwd=HERE,
            env=env,
            input=STDIN_AUDIT,
            capture_output=True,
            text=True,
        )
        if aud.returncode != 0:
            errors.append(f"Lean stdin audit failed:\n{aud.stdout}\n{aud.stderr}")
        else:
            for line in aud.stdout.splitlines():
                if line.startswith("IMPORT "):
                    mod = line[7:].strip()
                    imports.append(mod)
                    root = mod.split(".", 1)[0]
                    if root in ("Mathlib", "Aesop", "Qq", "Batteries", "ProofWidgets", "Plausible"):
                        mathlib_leaks.append(mod)
                elif line.startswith("DECL "):
                    mod, name, is_thm, axs = json.loads(line[5:])
                    decls.append({"module": mod, "name": name, "is_theorem": is_thm, "axioms": axs})
                    if axs:
                        axiom_violations.append({"name": name, "axioms": axs})
            if mathlib_leaks:
                errors.append(f"Mathlib/ecosystem transitive import leak detected: {mathlib_leaks[:5]}")
            if axiom_violations:
                errors.append(f"Non-zero axioms found on {len(axiom_violations)} declarations: {axiom_violations[:5]}")
            decl_names = {d["name"] for d in decls}
            missing = [f for f in EXPECTED_FLAGSHIPS if f not in decl_names]
            if missing:
                errors.append(f"Missing flagship unification theorems: {missing}")

    tamper_rejected = False
    if run_tamper and not errors:
        with tempfile.TemporaryDirectory() as td:
            bad_lean = Path(td) / "TamperMathlibImport.lean"
            bad_lean.write_text("import Mathlib.Data.Real.Basic\ntheorem t : True := trivial\n", encoding="utf-8")
            tamper_run = subprocess.run(
                [LEAN_BIN, str(bad_lean)],
                cwd=td,
                env=env,
                capture_output=True,
                text=True,
            )
            tamper_rejected = tamper_run.returncode != 0
            if not tamper_rejected:
                errors.append("Adversarial tamper `import Mathlib.Data.Real.Basic` unexpectedly compiled under Init-only LEAN_PATH!")

    status = "PASS" if not errors else "FAIL"
    receipt = {
        "schema_version": "1.0.0",
        "package": "KernelUnification",
        "toolchain": TOOLCHAIN,
        "status": status,
        "mathlib_excluded_from_lean_path": True,
        "transitive_imports_count": len(imports),
        "mathlib_leaks": mathlib_leaks,
        "declarations_total": len(decls),
        "theorems_total": sum(1 for d in decls if d["is_theorem"]),
        "flagships_verified": len(EXPECTED_FLAGSHIPS),
        "axiom_violations": axiom_violations,
        "tamper_mathlib_import_rejected": tamper_rejected,
        "sha256": {
            "KernelUnification.lean": sha256_file(lean_src),
        },
        "errors": errors,
    }
    if write_receipt and status == "PASS":
        (HERE / "unification-verification.json").write_text(
            json.dumps(receipt, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
    return status == "PASS", receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Mathlib-free 0-axiom KernelUnification.")
    parser.add_argument("--write-receipt", action="store_true")
    parser.add_argument("--skip-tamper", action="store_true")
    args = parser.parse_args(argv)
    ok, receipt = verify_unification(write_receipt=args.write_receipt, run_tamper=not args.skip_tamper)
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
