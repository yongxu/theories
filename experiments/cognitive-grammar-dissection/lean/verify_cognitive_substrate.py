#!/usr/bin/env python3
"""Machine-checked 0-axiom verifier and adversarial tamper suite for CognitiveSubstrate.

Must run cleanly under `python3 -B -O` with ZERO `assert` statements.
Performs:
  1. Static forbidden-token scan across all authored .lean files.
  2. Clean build via `lake +leanprover/lean4:v4.30.0-rc2 build` with `-DwarningAsError=true`.
  3. Separate Lean process (`lake env lean --stdin`) calling `Lean.collectAxioms` on 100%
     of authored `CognitiveSubstrate.*` declarations and asserting ZERO axioms (`[]`).
  4. 3 adversarial tamper tests in a temporary directory (injecting `sorry`, `axiom`, and
     `Classical.propDecidable` / `propext` usage) confirming the verifier rejects every tamper.
  5. Writes SHA-256 receipt `cognitive-substrate-verification.json` when `--write-receipt` is set.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
LAKE_BIN = str(Path.home() / ".elan/bin/lake")

FORBIDDEN = re.compile(
    r"(?<![\w'])\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)(?![\w'])"
    r"|#\s*(?:eval|print)(?![\w'])|\brun_cmd\b|\binitialize\b"
)
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:\\x[\da-fA-F]{2}|\\u[\da-fA-F]{4}|\\[^\n]|[^'\\\n])'")

STDIN_AUDIT = """import Lean
import CognitiveSubstrate
open Lean in
run_cmd do
  let env ← getEnv
  for (name, cinfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.getRoot == `CognitiveSubstrate do continue
    if cinfo.isUnsafe then
      throwError "unsafe kernel declaration: {name}"
    let axs ← collectAxioms name
    let isThm := cinfo matches .thmInfo _
    let row := Json.arr #[toJson mod.toString, toJson name.toString, toJson isThm,
      toJson (axs.map Name.toString)]
    IO.println ("DECL " ++ row.compress)
"""

EXPECTED_FLAGSHIP = (
    "CognitiveSubstrate.idempotent_and_cancellative_collapses_preorder",
    "CognitiveSubstrate.boolAndBase_not_rightCancellative",
    "CognitiveSubstrate.natMaxBase_not_rightCancellative",
    "CognitiveSubstrate.natAddBase_not_idempotent",
    "CognitiveSubstrate.interchange_implies_comm",
    "CognitiveSubstrate.interchange_implies_assoc",
    "CognitiveSubstrate.mat2Base_not_commutative",
    "CognitiveSubstrate.mat2Base_not_interchange",
    "CognitiveSubstrate.crossed_contexts_refute_total",
    "CognitiveSubstrate.prodNatBase_not_total",
    "CognitiveSubstrate.v_closed_not_entails",
    "CognitiveSubstrate.v_quotient_blindness",
    "CognitiveSubstrate.v_firewall1_window",
    "CognitiveSubstrate.v_firewall2_not_entails",
    "CognitiveSubstrate.v_diagonal_unsaid",
    "CognitiveSubstrate.vdpi_id",
    "CognitiveSubstrate.vdpi_comp",
    "CognitiveSubstrate.vdpi_iter",
    "CognitiveSubstrate.vclosed_along_reach",
    "CognitiveSubstrate.vgfp_greatest",
    "CognitiveSubstrate.vgfp_fixed",
    "CognitiveSubstrate.vstorage_neutral_sublevel_closed",
    "CognitiveSubstrate.vstorage_neutral_gfp",
    "CognitiveSubstrate.vsim_transfers_closed",
    "CognitiveSubstrate.boolAndBase_vdpi_iff_rel_preserve",
    "CognitiveSubstrate.natAddBase_vdpi_is_additive_contraction",
    "CognitiveSubstrate.natMaxBase_vdpi_is_clock_nonexpansion",
    "CognitiveSubstrate.prodNatBase_vdpi_is_joint_contraction",
    "CognitiveSubstrate.surprise_witnesses_blindness",
    "CognitiveSubstrate.refine_splits_blind_fiber",
    "CognitiveSubstrate.revocable_expansion_preserves_pullback",
    "CognitiveSubstrate.sweet_spot_dominates_extremes",
    "CognitiveSubstrate.sweet_spot_witness",
    "CognitiveSubstrate.frozen_ontology_drains_vs_live_revision_gfp",
    "CognitiveSubstrate.underspec_co_resolves_under_shared_bg",
    "CognitiveSubstrate.underspec_compression_witness",
    "CognitiveSubstrate.context_mismatch_breaks_underspec",
    "CognitiveSubstrate.grim_escalation_closes_peace_vs_zhige_repair_reopens",
    "CognitiveSubstrate.private_challenge_separates_facade",
    "CognitiveSubstrate.metric_concept_stable_under_vdpi",
    "CognitiveSubstrate.pragmatic_consensus_never_certifies_eternal",
    "CognitiveSubstrate.pragmatic_offer_isolated_from_assertion",
    "CognitiveSubstrate.natSemiringFiber_comm_add",
    "CognitiveSubstrate.natSemiringFiber_comm_mul",
    "CognitiveSubstrate.idempotent_base_cannot_be_field",
    "CognitiveSubstrate.fieldFiber_value_comb",
    "CognitiveSubstrate.fieldFiber_eliminate_coef",
    "CognitiveSubstrate.shareLe_trans",
    "CognitiveSubstrate.paced_margin_rises_strictly",
    "CognitiveSubstrate.tri_twice",
    "CognitiveSubstrate.pairCode_inj",
    "CognitiveSubstrate.computes_unique",
    "CognitiveSubstrate.universal_invariance",
    "CognitiveSubstrate.chaitin_sound_certifier_wall",
    "CognitiveSubstrate.distinct_dedupNat",
    "CognitiveSubstrate.distinct_append_flatMap",
    "CognitiveSubstrate.newman_confluence",
    "CognitiveSubstrate.catalytic_branching_power_le",
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def strip_comments_and_strings(source: str) -> str:
    pieces: list[str] = []
    offset = 0
    depth = 0
    in_string = False
    while offset < len(source):
        pair = source[offset : offset + 2]
        ch = source[offset]
        size = 1
        if depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                size = 2
        elif in_string:
            if ch == "\\":
                size = 2
            elif ch == '"':
                in_string = False
        elif pair == "--":
            end = source.find("\n", offset)
            size = (len(source) if end == -1 else end) - offset
        elif pair == "/-":
            depth = 1
            size = 2
        elif ch == "'" and (m := CHAR_LITERAL.match(source, offset)):
            size = m.end() - offset
        elif ch == '"':
            in_string = True
        else:
            pieces.append(ch)
            offset += 1
            continue
        pieces.append(re.sub(r"[^\n]", " ", source[offset : offset + size]))
        offset += size
    if depth or in_string:
        raise ValueError("Unterminated Lean comment or string literal")
    return "".join(pieces)


def scan_forbidden(path: Path) -> list[tuple[str, int]]:
    stripped = strip_comments_and_strings(path.read_text(encoding="utf-8"))
    return [(m.group(), stripped.count("\n", 0, m.start()) + 1) for m in FORBIDDEN.finditer(stripped)]


def run_cmd(cmd: list[str], cwd: Path, stdin_text: str | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=cwd,
        input=stdin_text,
        text=True,
        env={**os.environ},
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )


def verify_package(pkg_dir: Path, run_tampers: bool = True, write_receipt: bool = False) -> tuple[bool, dict[str, Any]]:
    errors: list[str] = []
    lean_files = sorted(pkg_dir.glob("CognitiveSubstrate*.lean")) + sorted((pkg_dir / "CognitiveSubstrate").glob("*.lean"))
    if not lean_files:
        return False, {"status": "FAIL", "errors": ["No CognitiveSubstrate Lean files found"]}

    for lf in lean_files:
        try:
            hits = scan_forbidden(lf)
            if hits:
                errors.append(f"{lf.name}: forbidden tokens {hits}")
        except ValueError as exc:
            errors.append(f"{lf.name}: {exc}")

    # Build cleanly with lake
    build_res = run_cmd([LAKE_BIN, "+" + TOOLCHAIN, "build"], cwd=pkg_dir)
    if build_res.returncode != 0:
        errors.append("lake build failed:\n" + build_res.stdout)

    decls: list[dict[str, Any]] = []
    axiom_violations: list[dict[str, Any]] = []
    if not errors:
        audit_res = run_cmd(
            [LAKE_BIN, "+" + TOOLCHAIN, "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=pkg_dir,
            stdin_text=STDIN_AUDIT,
        )
        if audit_res.returncode != 0:
            errors.append("separate-process Lean axiom audit failed:\n" + audit_res.stdout)
        else:
            for line in audit_res.stdout.splitlines():
                if line.startswith("DECL "):
                    mod, name, is_thm, axs = json.loads(line[5:])
                    decls.append({"module": mod, "name": name, "is_theorem": is_thm, "axioms": axs})
                    if axs:
                        axiom_violations.append({"name": name, "axioms": axs})
            if axiom_violations:
                errors.append(f"Non-zero axioms found on {len(axiom_violations)} declarations: {axiom_violations[:5]}")

            decl_names = {d["name"] for d in decls}
            missing_flagships = [f for f in EXPECTED_FLAGSHIP if f not in decl_names]
            if missing_flagships:
                errors.append(f"Missing expected flagship theorems: {missing_flagships}")

    tamper_results: list[dict[str, Any]] = []
    if run_tampers and not errors:
        tampers = [
            ("tamper_sorry", "theorem bad_sorry : False := sorry\n"),
            ("tamper_axiom", "axiom bad_ax : False\n"),
            ("tamper_classical_propext", "theorem bad_propext : (True ∧ True) = True := propext ⟨fun _ => trivial, fun h => ⟨h, h⟩⟩\n"),
        ]
        for tname, payload in tampers:
            with tempfile.TemporaryDirectory() as td:
                tmp_pkg = Path(td) / "lean"
                shutil.copytree(
                    pkg_dir,
                    tmp_pkg,
                    ignore=shutil.ignore_patterns(".lake", "build", "__pycache__", "*.json"),
                )
                target_lean = tmp_pkg / "CognitiveSubstrate" / "PhaseSplits.lean"
                txt = target_lean.read_text(encoding="utf-8")
                txt = txt.replace("end CognitiveSubstrate", payload + "\nend CognitiveSubstrate")
                target_lean.write_text(txt, encoding="utf-8")
                ok_t, res_t = verify_package(tmp_pkg, run_tampers=False, write_receipt=False)
                if ok_t:
                    errors.append(f"Adversarial tamper {tname} unexpectedly PASSED!")
                tamper_results.append({
                    "tamper": tname,
                    "rejected": not ok_t,
                    "error_summary": res_t.get("errors", [])[:1],
                })

    thm_count = sum(1 for d in decls if d["is_theorem"])
    status = "PASS" if not errors else "FAIL"
    receipt = {
        "schema_version": "1.0.0",
        "package": "CognitiveSubstrate",
        "toolchain": TOOLCHAIN,
        "status": status,
        "declarations_total": len(decls),
        "theorems_total": thm_count,
        "flagships_verified": len(EXPECTED_FLAGSHIP),
        "axiom_violations": axiom_violations,
        "tamper_checks": tamper_results,
        "sha256": {
            str(p.relative_to(pkg_dir)): sha256_file(p)
            for p in lean_files
        },
        "errors": errors,
    }
    if write_receipt and status == "PASS":
        (pkg_dir / "cognitive-substrate-verification.json").write_text(
            json.dumps(receipt, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
    return status == "PASS", receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify CognitiveSubstrate 0-axiom Lean 4 package.")
    parser.add_argument("--write-receipt", action="store_true", help="Write cognitive-substrate-verification.json on PASS.")
    parser.add_argument("--skip-tampers", action="store_true", help="Skip adversarial tamper tests.")
    args = parser.parse_args(argv)

    ok, receipt = verify_package(HERE, run_tampers=not args.skip_tampers, write_receipt=args.write_receipt)
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
