"""Verify the Init-only 0-axiom CognitiveGrammar Lean 4 package."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
LAKE = [str(Path.home() / ".elan/bin/lake"), "+" + TOOLCHAIN]
MODULES = ("Syntax", "Semantics", "Metatheory", "UCICLowering", "ParametricFiber", "LiveCognition")
FORBIDDEN = re.compile(
    r"(?<![\w'])\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)(?![\w'])"
    r"|#\s*(?:eval|print)(?![\w'])|\brun_cmd\b|\binitialize\b"
)
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:\\x[\da-fA-F]{2}|\\u[\da-fA-F]{4}|\\[^\n]|[^'\\\n])'")

FLAGSHIP_THEOREMS = (
    "CognitiveGrammar.reify_unfold_id",
    "CognitiveGrammar.unfold_reify_id",
    "CognitiveGrammar.metaApply_reify",
    "CognitiveGrammar.orderTower_lift_unfold",
    "CognitiveGrammar.shengTower_roundtrip",
    "CognitiveGrammar.coarsening_blindness",
    "CognitiveGrammar.exact_nominalization_iff_fiber_constant",
    "CognitiveGrammar.coarsening_loss_monotone_left",
    "CognitiveGrammar.coarsening_loss_monotone_right",
    "CognitiveGrammar.closed_along_reach",
    "CognitiveGrammar.gfp_greatest_invariant",
    "CognitiveGrammar.gfp_fixed",
    "CognitiveGrammar.river_persists_while_parts_always_change",
    "CognitiveGrammar.river_cont_gfp",
    "CognitiveGrammar.self_reification_diagonal_wall",
    "CognitiveGrammar.prop_self_reification_incomplete",
    "CognitiveGrammar.taint_le_refl",
    "CognitiveGrammar.taint_le_trans",
    "CognitiveGrammar.taint_join_le_left",
    "CognitiveGrammar.taint_join_le_right",
    "CognitiveGrammar.cleanS1_comb_seq",
    "CognitiveGrammar.firewall2_param_indep_not_entails",
    "CognitiveGrammar.firewall1_finite_prefix_cannot_certify_eternal",
    "CognitiveGrammar.dom_converse_iff_cod",
    "CognitiveGrammar.cod_converse_iff_dom",
    "CognitiveGrammar.mutual_symm",
    "CognitiveGrammar.mutual_iff_meet_converse",
    "CognitiveGrammar.gfp_renewal_fixed",
    "CognitiveGrammar.prc2_embed_preserves_cleanS1",
    "CognitiveGrammar.prc2_embed_preserves_loss",
    "CognitiveGrammar.prc2_embed_family_exact",
    "CognitiveGrammar.lowering_preserves_taint",
    "CognitiveGrammar.lowering_preserves_cleanS1",
    "CognitiveGrammar.costFiber_valid",
    "CognitiveGrammar.costFiber_not_idempotent",
    "CognitiveGrammar.costFiber_not_total",
    "CognitiveGrammar.quasiMetric_dpi_id",
    "CognitiveGrammar.quasiMetric_dpi_comp",
    "CognitiveGrammar.orderTower_preserves_dpi",
    "CognitiveGrammar.orderTower_unfold_dpi",
    "CognitiveGrammar.projectionStage_toLossTag_mono",
    "CognitiveGrammar.parametric_coarsening_blindness",
    "CognitiveGrammar.stage1_unitary_preserves_reach",
    "CognitiveGrammar.lossy_stage_requires_fiber_constancy",
    "CognitiveGrammar.surprise_refutes_current_summary",
    "CognitiveGrammar.refinement_separates_witness",
    "CognitiveGrammar.refinement_preserves_prior_distinctions",
    "CognitiveGrammar.refinement_is_revocable",
    "CognitiveGrammar.ctxMonitor_windowClosed",
    "CognitiveGrammar.live_revision_preserves_firewall1",
    "CognitiveGrammar.live_revision_preserves_firewall2",
)

AUDIT_SCRIPT = """import Lean
import CognitiveGrammar
open Lean in
#eval show MetaM Unit from return ()
"""

# Separate Lean process script using `run_cmd` (only in the temporary stdin audit script, never in source files).
STDIN_AUDIT = """import Lean
import CognitiveGrammar
open Lean in
run_cmd do
  let env ← getEnv
  for (name, cinfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.getRoot == `CognitiveGrammar do continue
    if cinfo.isUnsafe then
      throwError "unsafe kernel declaration: {name}"
    let axs ← collectAxioms name
    let isThm := cinfo matches .thmInfo _
    let row := Json.arr #[toJson mod.toString, toJson name.toString, toJson isThm,
      toJson (axs.map Name.toString)]
    IO.println ("DECL " ++ row.compress)
"""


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
        raise SystemExit("Unterminated Lean comment or string literal")
    return "".join(pieces)


def scan_forbidden(path: Path) -> None:
    stripped = strip_comments_and_strings(path.read_text(encoding="utf-8"))
    hits = [(m.group(), stripped.count("\n", 0, m.start()) + 1) for m in FORBIDDEN.finditer(stripped)]
    if hits:
        raise SystemExit(f"{path.name}: forbidden tokens found: {hits}")


def run(cmd: list[str], *, source: str | None = None) -> subprocess.CompletedProcess[str]:
    env = {**os.environ}
    res = subprocess.run(
        cmd,
        cwd=ROOT,
        input=source,
        text=True,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    if res.returncode != 0:
        raise SystemExit(f"Command failed ({res.returncode}): {' '.join(cmd)}\n{res.stdout}")
    return res


def main() -> None:
    lean_files = [ROOT / "CognitiveGrammar.lean"] + [
        ROOT / "CognitiveGrammar" / f"{mod}.lean" for mod in MODULES
    ]
    hashes: dict[str, str] = {}
    for p in [*lean_files, ROOT / "lakefile.toml", ROOT / "lean-toolchain"]:
        if not p.exists():
            raise SystemExit(f"Missing file: {p}")
        hashes[str(p.relative_to(ROOT))] = hashlib.sha256(p.read_bytes()).hexdigest()
        if p.suffix == ".lean":
            scan_forbidden(p)

    # Build with warnings as errors
    run([*LAKE, "--wfail", "build", "CognitiveGrammar"])
    lean_bin = run([*LAKE, "env", "which", "lean"]).stdout.strip()
    lean_path = run([*LAKE, "env", "printenv", "LEAN_PATH"]).stdout.strip()
    env = {**os.environ, "LEAN_PATH": lean_path}
    audit_res = subprocess.run(
        [lean_bin, "-DwarningAsError=true", "--stdin"],
        cwd=ROOT,
        input=STDIN_AUDIT,
        text=True,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    if audit_res.returncode != 0:
        raise SystemExit(f"Lean audit failed:\n{audit_res.stdout}")

    rows = [
        json.loads(line[5:])
        for line in audit_res.stdout.splitlines()
        if line.startswith("DECL ")
    ]
    if not rows:
        raise SystemExit("No declarations audited from CognitiveGrammar")

    axiom_violations: dict[str, list[str]] = {}
    theorem_map: dict[str, list[str]] = {}
    all_decls = 0
    all_thms = 0
    for mod_name, decl_name, is_thm, axioms in rows:
        all_decls += 1
        if is_thm:
            all_thms += 1
            theorem_map[decl_name] = axioms
        if axioms:
            axiom_violations[decl_name] = axioms

    if axiom_violations:
        raise SystemExit(f"Non-empty axioms detected: {json.dumps(axiom_violations, indent=2)}")

    missing_flagships = [t for t in FLAGSHIP_THEOREMS if t not in theorem_map]
    if missing_flagships:
        raise SystemExit(f"Missing flagship theorems: {missing_flagships}")

    receipt = {
        "package": "cognitive-grammar",
        "toolchain": TOOLCHAIN,
        "axiom_profile": [],
        "modules": [f"CognitiveGrammar.{m}" for m in MODULES],
        "decl_count": all_decls,
        "theorem_count": all_thms,
        "flagship_theorems": {t: theorem_map[t] for t in FLAGSHIP_THEOREMS},
        "file_sha256": hashes,
    }
    out_path = ROOT / "cognitive-grammar-verification.json"
    out_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"OK: 0 axioms across all {all_thms} theorems "
        f"({len(FLAGSHIP_THEOREMS)} flagship theorems, {all_decls} decls)"
    )


if __name__ == "__main__":
    main()
