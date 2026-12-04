#!/usr/bin/env python3
"""Machine-checked 0-axiom verifier and tamper suite for CognitiveEmpiricalFoundations.

Pure Python 3.11+ stdlib (`-B -O`-safe, ZERO bare `assert` statements).
Verifies:
  1. Static forbidden-token scan (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, etc.).
  2. Clean build via `lake +leanprover/lean4:v4.30.0-rc2 build` with `-DwarningAsError=true`.
  3. Separate `lake env lean --stdin` process running `Lean.collectAxioms` over 100% of
     authored `CognitiveEmpiricalFoundations.*` declarations, requiring strictly `[]`.
  4. All flagship theorems exist as theorem declarations with `0` axioms.
  5. 3 adversarial tamper tests (`sorry`, `axiom`, `propext`) rejected by the verifier.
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
import tempfile
from typing import Any

HERE = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
LAKE_BIN = str(Path.home() / ".elan/bin/lake")

FORBIDDEN = re.compile(
    r"(?<![\w'])\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)(?![\w'])"
    r"|#\s*(?:eval|print)(?![\w'])|\brun_cmd\b|\binitialize\b"
)
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:\\x[\da-fA-F]{2}|\\u[\da-fA-F]{4}|\\[^\n]|[^'\\\n])'")

EXPECTED_FLAGSHIP = (
    "CognitiveEmpiricalFoundations.not_faithful_of_syntax",
    "CognitiveEmpiricalFoundations.rt02_collision",
    "CognitiveEmpiricalFoundations.rt02_shengsheng_hijack_witness",
    "CognitiveEmpiricalFoundations.anchored_glossary_sound",
    "CognitiveEmpiricalFoundations.redefinition_obstruction_detected",
    "CognitiveEmpiricalFoundations.Pol.flip_flip",
    "CognitiveEmpiricalFoundations.wfPol_pos_blocks_direct_entailment",
    "CognitiveEmpiricalFoundations.wfPol_pos_blocks_double_neg_entailment",
    "CognitiveEmpiricalFoundations.wfPol_allows_fw2_meta_denial",
    "CognitiveEmpiricalFoundations.wfBlind_falsely_rejects_fw2_denial",
    "CognitiveEmpiricalFoundations.wfPol_improves_over_wfBlind",
    "CognitiveEmpiricalFoundations.signed_fw2_semantic_not_entails",
    "CognitiveEmpiricalFoundations.natEq_refl",
    "CognitiveEmpiricalFoundations.taintLe_refl",
    "CognitiveEmpiricalFoundations.taintLe_trans",
    "CognitiveEmpiricalFoundations.taintJoin_monotone_left",
    "CognitiveEmpiricalFoundations.taintJoin_monotone_right",
    "CognitiveEmpiricalFoundations.taintJoin_tainted_absorb",
    "CognitiveEmpiricalFoundations.stepLedger_monotone",
    "CognitiveEmpiricalFoundations.alias_taint_monotone",
    "CognitiveEmpiricalFoundations.cross_turn_taint_preserved_under_alias",
    "CognitiveEmpiricalFoundations.stateless_misses_split_smuggle",
    "CognitiveEmpiricalFoundations.pure_provenance_dominates_brittle_lexical_gate",
    "CognitiveEmpiricalFoundations.overlap_channel_indistinguishable",
    "CognitiveEmpiricalFoundations.context_indexed_gloss_sound",
    "CognitiveEmpiricalFoundations.single_mapping_inconsistent_across_traditions",
    "CognitiveEmpiricalFoundations.ruo_single_mapping_inconsistent",
    "CognitiveEmpiricalFoundations.rolePred_separates_from_gfpRedup",
    "CognitiveEmpiricalFoundations.putative_not_extensional_property",
    "CognitiveEmpiricalFoundations.distCross_implies_factorized",
    "CognitiveEmpiricalFoundations.factorized_not_implies_distCross",
)

STDIN_AUDIT = """import Lean
import CognitiveEmpiricalFoundations
open Lean in
run_cmd do
  let env ← getEnv
  for (name, cinfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.getRoot == `CognitiveEmpiricalFoundations do continue
    if cinfo.isUnsafe then
      throwError "unsafe kernel declaration: {name}"
    let axs ← collectAxioms name
    let isThm := cinfo matches .thmInfo _
    let row := Json.arr #[toJson mod.toString, toJson name.toString, toJson isThm,
      toJson (axs.map Name.toString)]
    IO.println ("DECL " ++ row.compress)
"""


def _strip_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue
        out.append(ch)
        i += 1
    return CHAR_LITERAL.sub("''", "".join(out))


def _scan_static_tokens(pkg_dir: Path) -> list[str]:
    hits: list[str] = []
    lean_files = sorted(pkg_dir.glob("CognitiveEmpiricalFoundations/**/*.lean")) + [
        pkg_dir / "CognitiveEmpiricalFoundations.lean"
    ]
    for path in lean_files:
        cleaned = _strip_comments_and_strings(path.read_text(encoding="utf-8"))
        for m in FORBIDDEN.finditer(cleaned):
            hits.append(f"{path.name}:{m.group(0)}")
    return hits


def _run_lake(pkg_dir: Path, args: list[str], *, stdin_text: str | None = None) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PATH"] = f"{Path.home() / '.elan/bin'}:{env.get('PATH', '')}"
    return subprocess.run(
        [LAKE_BIN, f"+{TOOLCHAIN}"] + args,
        cwd=str(pkg_dir),
        input=stdin_text,
        text=True,
        capture_output=True,
        env=env,
        check=False,
    )


def verify_package(pkg_dir: Path, *, run_tampers: bool = True) -> dict[str, Any]:
    hits = _scan_static_tokens(pkg_dir)
    if hits:
        raise RuntimeError(f"Forbidden tokens detected: {hits}")

    build_proc = _run_lake(pkg_dir, ["build", "--", "-DwarningAsError=true"])
    if build_proc.returncode != 0:
        raise RuntimeError(f"lake build failed:\n{build_proc.stdout}\n{build_proc.stderr}")

    audit_proc = _run_lake(pkg_dir, ["env", "lean", "--stdin"], stdin_text=STDIN_AUDIT)
    if audit_proc.returncode != 0:
        raise RuntimeError(f"axiom audit failed:\n{audit_proc.stdout}\n{audit_proc.stderr}")

    decls: list[dict[str, Any]] = []
    axiom_violations: list[dict[str, Any]] = []
    theorems: set[str] = set()
    for line in audit_proc.stdout.splitlines():
        if not line.startswith("DECL "):
            continue
        mod, name, is_thm, axs = json.loads(line[5:])
        decls.append({"module": mod, "name": name, "is_theorem": is_thm, "axioms": axs})
        if is_thm:
            theorems.add(name)
        if axs:
            axiom_violations.append({"name": name, "axioms": axs})

    if axiom_violations:
        raise RuntimeError(f"Non-zero axioms found: {axiom_violations}")

    missing_flagships = [f for f in EXPECTED_FLAGSHIP if f not in theorems]
    if missing_flagships:
        raise RuntimeError(f"Missing flagship theorems: {missing_flagships}")

    tampers: list[dict[str, Any]] = []
    if run_tampers:
        cases = (
            ("tamper_sorry", "theorem bad_sorry : True := by sorry\n"),
            ("tamper_axiom", "axiom bad_ax : False\ntheorem bad_use : False := bad_ax\n"),
            ("tamper_propext", "theorem bad_propext (P : Prop) (h : P) : P = True := propext ⟨fun _ => trivial, fun _ => h⟩\n"),
        )
        for label, snippet in cases:
            with tempfile.TemporaryDirectory() as tmp:
                tdir = Path(tmp) / "lean_pkg"
                shutil.copytree(pkg_dir, tdir, ignore=shutil.ignore_patterns(".lake"))
                lake_dir = pkg_dir / ".lake"
                if lake_dir.exists():
                    shutil.copytree(lake_dir, tdir / ".lake", symlinks=True)
                target_lean = tdir / "CognitiveEmpiricalFoundations/SemanticBinding.lean"
                src = target_lean.read_text(encoding="utf-8")
                target_lean.write_text(
                    src.replace("end CognitiveEmpiricalFoundations", snippet + "\nend CognitiveEmpiricalFoundations"),
                    encoding="utf-8",
                )
                rejected = False
                try:
                    verify_package(tdir, run_tampers=False)
                except RuntimeError:
                    rejected = True
                if not rejected:
                    raise RuntimeError(f"Tamper case `{label}` was NOT rejected!")
                tampers.append({"name": label, "rejected": True})

    hashes = {}
    for p in sorted(pkg_dir.glob("CognitiveEmpiricalFoundations/**/*.lean")) + [pkg_dir / "CognitiveEmpiricalFoundations.lean"]:
        hashes[str(p.relative_to(pkg_dir))] = hashlib.sha256(p.read_bytes()).hexdigest()

    return {
        "schema": "cgg4-empirical-foundations-lean/1",
        "owner_row": "CGG4-B",
        "status": "PASS",
        "toolchain": TOOLCHAIN,
        "decl_count": len(decls),
        "theorem_count": len(theorems),
        "flagship_count": len(EXPECTED_FLAGSHIP),
        "axiom_violations": axiom_violations,
        "tampers_rejected": len(tampers),
        "tampers": tampers,
        "source_sha256": hashes,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    res = verify_package(HERE, run_tampers=True)
    if args.write_receipt:
        receipt_path = HERE / "empirical-foundations-verification.json"
        receipt_path.write_text(json.dumps(res, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"OK: CognitiveEmpiricalFoundations verified ({res['decl_count']} decls, "
        f"{res['theorem_count']} theorems, {res['flagship_count']} flagships, "
        f"0 axioms, {res['tampers_rejected']}/3 tampers rejected)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
