#!/usr/bin/env python3
"""Hardened -O-safe verifier for Paper 6 (The Universal Grammar of Multi-Level Codes, row PP3).

Stdlib + pypdf (for strict PDF object/stream validation), zero bare `assert`s. Separates two explicit checks:
- Layer A (Receipt Consistency, Source-Declaration Reconciliation, SHA-256, & MC3 Blob Integrity):
  *Important scope note:* Layer A verifies strict consistency against the passed Lean receipt
  (`multi-level-codes-verification.json`) and on-disk `.lean` sources; to re-run the Lean 4
  compiler itself from scratch, execute `check_multi_level_codes.py -O`.
  1. Validates `multi-level-codes-verification.json` with strict boolean/type checks (`status ==
     "passed"`, `source_unchanged_during_check is True`, `kernel_checked is True` per module),
     non-empty `source_paths` and `source_sha256` covering all 4 `MultiLevelCodes` modules, explicit
     `axiom_dependencies` entry (no default-empty fallback) for every declaration, `[]` on every L1
     declaration (`Core`, `Learning`), standard Mathlib subset on `Dynamics`, and 100% SHA-256 match.
  2. Parses all uncommented declarations in `MultiLevelCodes/*.lean` and reconciles their exact
     `(qualified_id, kind, line)` triples against both receipt and `CITATION-MANIFEST.json`, while
     enforcing zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `lemma`, `class`, `opaque`,
     `private`, or `implemented_by`.
  3. Verifies every external anchor in `manifest["external_anchors"]` (`Becoming.*`, `OpenOntology.*`)
     against its actual `.lean` file and line number on disk.
  4. Recomputes all 9 `MC3` verdicts directly from `results.json` numerical grids + `FREEZE-SPEC.json`
     thresholds (`5/9 PASS`, `4/9 FAIL`), checks `FREEZE-SPEC.json` SHA-256 parity, and (unless
     `--skip-git`) binds `FREEZE-SPEC.json`, `sim_core.py`, `results.json`, and `RESULTS.md` to exact
     git commit blobs on the `mc3_freeze` -> `mc3_results` ancestry chain.
- Layer B (Manuscripts, External Anchors, 4-Column Audit Table, Empirical Fidelity, & Syntactic Lint):
  5. Checks presence of `paper6-universal-grammar-of-multilevel-codes.md`,
     `paper6-glyph-kernel-companion.zh.md`, `README.md`, `companion/REFEREE-GUIDE.md`, and
     `companion/REFEREE-AUDIT-LOG.md`.
  6. Validates EVERY backticked `MultiLevelCodes.*`, `Becoming.*`, and `OpenOntology.*` identifier
     across all manuscript/companion files against `CITATION-MANIFEST.json` (`declarations`, module
     names, and `external_anchors`).
  7. Validates ALL 4 columns of Paper 6 §8 Premise-to-Claim Audit Table (`Substantive Claim | File:Line
     | Qualified ID | Key Premises, Axioms & Falsifier`), exact axiom attribution, and 100% theorem coverage.
  8. Enforces Firewall 1 empirical number parity (`0.0100`, `0.9938`, `0.0105`, `0.9907`, `0.0115`,
     `0.2037`, `0.0648`, `0.0574`, `0.001445`, `0.081840`, `0.073725`, `5/9`) plus syntactic Firewall-2
     hygiene linting (note: token linting is a syntactic floor and cannot certify semantic semantics).
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

try:
    import pypdf
except ImportError:
    pypdf = None

sys.dont_write_bytecode = True

_REPO_ROOT_FOR_IMPORT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT_FOR_IMPORT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT_FOR_IMPORT))

from papers.paperkit import lean as paperkit_lean  # noqa: E402

EXPECTED_PUB_ARTIFACTS = frozenset({
    "papers/multilevel-optimal-codes/figures/fig1_decoupling_phase_and_lockin.svg",
    "papers/multilevel-optimal-codes/figures/fig2_bottleneck_mc3_vs_mc4_coverage.svg",
    "papers/multilevel-optimal-codes/figures/fig3_crawford_sobel_probes_and_rl.svg",
    "papers/multilevel-optimal-codes/paper6-universal-grammar-of-multilevel-codes.tex",
    "papers/multilevel-optimal-codes/paper6-universal-grammar-of-multilevel-codes.pdf",
})

APPROVED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
ZERO_AXIOM_MODULES = frozenset({
    "MultiLevelCodes.Core",
    "MultiLevelCodes.CoreTheory",
    "MultiLevelCodes.CoreWitnesses",
    "MultiLevelCodes.Learning",
})
KNOWN_MODULE_NAMES = frozenset({
    "MultiLevelCodes",
    "MultiLevelCodes.Core",
    "MultiLevelCodes.CoreTheory",
    "MultiLevelCodes.CoreWitnesses",
    "MultiLevelCodes.Learning",
    "MultiLevelCodes.Dynamics",
    "MultiLevelCodes.DynamicsTheory",
    "MultiLevelCodes.DynamicsWitnesses",
    "Becoming.Joining",
    "Becoming.Kernel.Modal",
    "Becoming.SharedCodes",
    "Becoming.PerformativeRecognition",
    "Becoming.EvaluativeIndependence",
    "Becoming.ScaleIrreducibility",
    "ScaleIrreducibility",
    "OpenOntology",
    "OpenOntology.Core",
})
FORBIDDEN_LEAN_TOKENS_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|lemma|class|opaque|private|implemented_by)\b"
)
BACKTICK_QUAL_RE = re.compile(
    r"`((?:MultiLevelCodes|Becoming|OpenOntology|ScaleIrreducibility)(?:\.[A-Za-z0-9_.']+)?)`"
)
DECL_DEF_RE = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:noncomputable\s+)?(theorem|def|structure|inductive|abbrev)\s+([A-Za-z0-9_.']+)(?:\s|:|\{|\[|\(|$)"
)
REQUIRED_EMPIRICAL_LITERALS = (
    "0.0100",
    "0.9938",
    "0.0105",
    "0.9907",
    "0.0115",
    "0.2037",
    "0.0648",
    "0.0574",
    "0.001445",
    "0.081840",
    "0.073725",
)


REQUIRED_MC4_LITERALS = (
    "0.1444",
    "0.2148",
    "0.0926",
    "0.027511",
    "96.03",
    "0.5510",
    "31.07",
)

REQUIRED_MC3_R2_LITERALS = (
    "0.035180",
    "0.027509",
    "0.044850",
    "0.1241",
)


def recompute_mc3_r2_verdicts(r2_data: dict) -> list[dict[str, object]]:
    """Independently recompute all 8 MC3-R2 verdicts from raw `results_r2.json` tables."""
    b_lk = r2_data["exp_b2_primer"]["lookup"]
    p_lk = r2_data["exp_c2_probe_regimes"]["probe_sweep"]["lookup"]
    k_lk = r2_data["exp_c2_probe_regimes"]["knife_edge"]["lookup"]
    b0, b05 = b_lk["0.0"], b_lk["0.05"]
    k0, k15, k25, k60, k70, k90 = (
        p_lk["0.0"],
        p_lk["0.15"],
        p_lk["0.25"],
        p_lk["0.6"],
        p_lk["0.7"],
        p_lk["0.9"],
    )
    b25, b26, b35 = k_lk["0.25"], k_lk["0.26"], k_lk["0.35"]
    return [
        {
            "id": "P-B2-1",
            "pass": bool(
                b0["comp_pos_primer_full_mean"] > 0.99
                and b0["comp_pos_primer_unseen_mean"] > 0.99
                and b0["comp_pos_random_full_mean"] < 0.40
            ),
        },
        {
            "id": "P-B2-2",
            "pass": bool(
                b05["comp_shared_primer_full_mean"] > 0.90
                and b05["comp_shared_primer_unseen_mean"] > 0.90
                and b05["comp_pos_random_full_mean"] < 0.25
            ),
        },
        {
            "id": "P-B2-3",
            "pass": bool((b05["comp_shared_primer_full_mean"] - b05["comp_pos_primer_full_mean"]) > 0.15),
        },
        {
            "id": "P-C2-1",
            "pass": bool(
                k0["active_mean"] < 1.2
                and k0["mse_mean"] > 0.080
                and k15["active_mean"] < 1.2
                and k15["mse_mean"] > 0.080
            ),
        },
        {
            "id": "P-C2-2",
            "pass": bool(1.8 <= k25["active_mean"] <= 2.1 and abs(k25["mse_mean"] - 0.075278) < 0.005),
        },
        {"id": "P-C2-3", "pass": bool(k60["active_mean"] <= 3.1 and k60["mse_mean"] < 0.045)},
        {
            "id": "P-C2-4",
            "pass": bool(
                k70["active_mean"] >= 6.0
                and k70["mse_mean"] < 0.005
                and k90["active_mean"] >= 6.0
                and k90["mse_mean"] < 0.005
            ),
        },
        {
            "id": "P-C2-5",
            "pass": bool(
                b25["active_mean"] > 1.20
                and b26["active_mean"] <= 1.05
                and b26["mse_mean"] > 0.082
                and b35["active_mean"] <= 1.05
                and b35["mse_mean"] > 0.082
            ),
        },
    ]


def recompute_mc4_verdicts(mc4_data: dict) -> list[dict[str, object]]:
    """Independently recompute all 8 MC4 verdicts from raw `mc4_results.json` tables."""
    b_lk = mc4_data["exp_b_coverage_intervention"]["lookup"]
    c_lk = mc4_data["exp_c_probe_sweep_and_escape"]["lookup"]
    trap = mc4_data["exp_c_probe_sweep_and_escape"]["trap_test"]
    bio = mc4_data["real_bio_genetic_code"]
    uni = mc4_data["real_unicode_cjk_quotient"]
    rlc = mc4_data["real_ai_rl_compositional"]
    rlb = mc4_data["real_ai_rl_biased_cheaptalk"]

    b0, b005 = b_lk["0.0"], b_lk["0.05"]
    c90 = c_lk["0.90"]
    return [
        {"id": "P-B4", "pass": bool(b0["covered_comp_full_mean"] > 0.95 and b0["covered_injectivity_mean"] > 0.95)},
        {"id": "P-B5", "pass": bool(b005["covered_comp_full_mean"] - 0.064815 > 0.50)},
        {"id": "P-C4", "pass": bool(c90["probed_active_mean"] >= 4.0 and c90["probed_mse_mean"] < 0.015)},
        {"id": "P-C5", "pass": bool(trap["trapped_active_mean"] <= 1.1 and trap["escaped_active_mean"] >= 3.0)},
        {"id": "P-R1", "pass": bool(bio["preservation_percentile"] > 98.0)},
        {"id": "P-R2", "pass": bool(uni["variant_compression_ratio"] > 0.15 and uni["living_lang_to_script_ratio"] > 20.0)},
        {"id": "P-R3", "pass": bool(rlc["unseen_gain"] > 0.40)},
        {"id": "P-R4", "pass": bool(rlb["unprobed_mse_mean"] > 0.065 and rlb["mse_reduction"] > 0.030)},
    ]


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip Lean comments and string literals without bare assert."""
    return paperkit_lean.mask(source, mask_strings=True)


def parse_lean_declarations(module: str, source_text: str) -> dict[str, tuple[str, int]]:
    """Parse top-level authored declarations `(qualified_id -> (kind, 1-based line))`."""
    cleaned = strip_lean_comments_and_strings(source_text)
    parsed_ns = paperkit_lean.parse_lean_file_decls(source_text)
    parsed: dict[str, tuple[str, int]] = {}
    for idx, line in enumerate(cleaned.splitlines(), 1):
        m = DECL_DEF_RE.match(line)
        if not m:
            continue
        kind, raw_name = m.group(1), m.group(2)
        if idx in parsed_ns:
            qid = parsed_ns[idx][1]
        else:
            qid = raw_name if raw_name.startswith(module + ".") else f"{module}.{raw_name}"
        parsed[qid] = (kind, idx)
    return parsed


def recompute_mc3_verdicts(lab_data: dict) -> list[dict[str, object]]:
    """Independently recompute all 9 MC3 verdicts from raw `results.json` lookup tables."""
    exp_a = lab_data["exp_a_decoupling"]
    a_lk = exp_a["lookup"]
    a_lock = exp_a["lockin_test"]
    b_lk = lab_data["exp_b_bottleneck"]["lookup"]
    c_lk = lab_data["exp_c_strategic_collapse"]["lookup"]

    bal = a_lock["balanced"]["mean_final_decoupled"]
    locked = a_lock["locked_surface"]["mean_final_decoupled"]
    b1 = b_lk["9|0.0"]
    b2 = b_lk["9|0.05"]
    b3 = b_lk["6|0.3"]
    c1 = c_lk["0.0"]
    c2_vals = [c_lk[b] for b in ("0.25", "0.35", "0.5")]
    c3 = c_lk["0.35"]

    return [
        {"id": "P-A1", "pass": bool(a_lk["10.0|1.0"] < 0.15 and a_lk["10.0|5.0"] > 0.85)},
        {"id": "P-A2", "pass": bool(a_lk["0.0|12.0"] < 0.15)},
        {"id": "P-A3", "pass": bool(locked < 0.15 and (bal - locked) > 0.50)},
        {
            "id": "P-B1",
            "pass": bool(
                b1["comp_full_mean"] > 0.90
                and b1["comp_unseen_mean"] > 0.90
                and b1["flat_full_mean"] < 0.45
                and b1["flat_unseen_mean"] < 0.15
            ),
        },
        {"id": "P-B2", "pass": bool(b2["comp_full_mean"] > 0.80)},
        {"id": "P-B3", "pass": bool(b3["comp_full_mean"] < 0.70)},
        {"id": "P-C1", "pass": bool(c1["unprobed_mse_mean"] < 0.005 and c1["unprobed_active_mean"] >= 6.0)},
        {
            "id": "P-C2",
            "pass": bool(all(v["unprobed_mse_mean"] > 0.078 and v["unprobed_active_mean"] < 1.5 for v in c2_vals)),
        },
        {
            "id": "P-C3",
            "pass": bool(
                c3["probed_mse_mean"] < 0.025
                and (c3["unprobed_mse_mean"] - c3["probed_mse_mean"]) > 0.05
                and c3["probed_active_mean"] >= 3.0
            ),
        },
    ]


def git_blob_sha(root: Path, rev_or_path: str, is_disk: bool = False) -> str | None:
    """Compute git blob hash for a working-tree file or commit:path."""
    cmd = ["git", "-C", str(root), "hash-object", rev_or_path] if is_disk else ["git", "-C", str(root), "rev-parse", rev_or_path]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    return proc.stdout.strip() if proc.returncode == 0 else None


def check_layer_a(
    root: Path,
    manifest: dict,
    skip_git: bool,
    *,
    gate_mode: bool = False,
    notices: list[str] | None = None,
) -> list[str]:
    """Validate Lean receipt, source reconciliation, SHA-256s, external anchors, and MC3 freeze integrity."""
    errors: list[str] = []
    lean_base = root / "experiments/integrated-correction/general-framework/generative-basis/lean"
    rec_rel = manifest["generated_from_receipt"]["path"]
    rec_path = root / rec_rel
    if not rec_path.is_file():
        return [f"Layer A: Missing receipt {rec_path}"]

    rec = json.loads(rec_path.read_text(encoding="utf-8"))
    if rec.get("status") != "passed":
        errors.append(f"Layer A: Receipt status is {rec.get('status')!r}, expected 'passed'")
    if rec.get("toolchain") != manifest["generated_from_receipt"]["toolchain"]:
        errors.append("Layer A: Toolchain mismatch between manifest and receipt")
    if rec.get("source_unchanged_during_check") is not True:
        errors.append("Layer A: Receipt source_unchanged_during_check must be boolean true")
    not_aud = rec.get("not_audited_by_name")
    if not_aud is not None:
        if not isinstance(not_aud, dict):
            errors.append("Layer A: Receipt not_audited_by_name must be a dict")
        elif not_aud.get("private") or not_aud.get("unnamed_instance_lines"):
            errors.append("Layer A: Non-empty not_audited_by_name in receipt")

    expected_mc_mods = {
        "MultiLevelCodes",
        "MultiLevelCodes.Core",
        "MultiLevelCodes.CoreTheory",
        "MultiLevelCodes.CoreWitnesses",
        "MultiLevelCodes.Learning",
        "MultiLevelCodes.Dynamics",
        "MultiLevelCodes.DynamicsTheory",
        "MultiLevelCodes.DynamicsWitnesses",
    }
    src_paths = rec.get("source_paths")
    src_shas = rec.get("source_sha256")
    if not isinstance(src_paths, dict) or not isinstance(src_shas, dict) or not src_paths or not src_shas:
        errors.append("Layer A: Receipt source_paths / source_sha256 must be non-empty dicts")
        src_paths = src_paths if isinstance(src_paths, dict) else {}
        src_shas = src_shas if isinstance(src_shas, dict) else {}
    if not (expected_mc_mods <= set(src_paths.keys())) or set(src_paths.keys()) != set(src_shas.keys()):
        errors.append("Layer A: source_paths / source_sha256 do not cover all MultiLevelCodes modules")

    parsed_source_decls: dict[str, tuple[str, str, int]] = {}
    file_lines_cache: dict[str, list[str]] = {}
    for mod, rel in sorted(src_paths.items()):
        fpath = lean_base / rel
        if not fpath.is_file():
            errors.append(f"Layer A: Missing Lean source file {fpath} for {mod}")
            continue
        raw_bytes = fpath.read_bytes()
        actual_sha = hashlib.sha256(raw_bytes).hexdigest()
        if actual_sha != src_shas.get(mod):
            errors.append(f"Layer A: SHA-256 mismatch for {mod} ({rel})")
        text = raw_bytes.decode("utf-8")
        rel_repo = f"experiments/integrated-correction/general-framework/generative-basis/lean/{rel}"
        file_lines_cache[rel_repo] = text.splitlines()
        if mod in expected_mc_mods:
            cleaned = strip_lean_comments_and_strings(text)
            bad = FORBIDDEN_LEAN_TOKENS_RE.search(cleaned)
            if bad:
                errors.append(f"Layer A: Forbidden Lean token {bad.group(0)!r} in {rel_repo}")
            for qid, (kind, lno) in parse_lean_declarations(mod, text).items():
                parsed_source_decls[qid] = (mod, kind, lno)

    modules_list = rec.get("modules")
    if not isinstance(modules_list, list):
        errors.append("Layer A: Receipt modules must be a list")
        modules_list = []

    rec_decls: dict[str, dict] = {}
    seen_mods: set[str] = set()
    for m in modules_list:
        mod = m.get("module")
        if not isinstance(mod, str):
            errors.append("Layer A: Module entry missing string 'module'")
            continue
        seen_mods.add(mod)
        if m.get("kernel_checked") is not True:
            errors.append(f"Layer A: Module {mod} kernel_checked is not boolean true")
        ax_deps = m.get("axiom_dependencies")
        decls = m.get("declarations")
        if not isinstance(ax_deps, dict) or not isinstance(decls, list):
            errors.append(f"Layer A: Module {mod} missing dict axiom_dependencies or list declarations")
            continue
        for d in decls:
            qname = d["name"]
            if qname not in ax_deps or not isinstance(ax_deps[qname], list):
                errors.append(f"Layer A: Missing explicit axiom_dependencies list for {qname} in {mod}")
                continue
            axs = ax_deps[qname]
            if mod in ZERO_AXIOM_MODULES and axs:
                errors.append(f"Layer A: Non-zero axioms {axs} on L1 declaration {qname}")
            if not (set(axs) <= APPROVED_AXIOMS):
                errors.append(f"Layer A: Unapproved axioms {axs} on {qname}")
            rec_decls[qname] = {"module": mod, "kind": d["kind"], "axioms": sorted(axs)}

    if seen_mods != expected_mc_mods:
        errors.append(f"Layer A: Receipt module set {sorted(seen_mods)} != expected {sorted(expected_mc_mods)}")

    seen_ids: set[str] = set()
    for entry in manifest.get("declarations", []):
        qid = entry["qualified_id"]
        seen_ids.add(qid)
        if qid not in rec_decls:
            errors.append(f"Layer A: Manifest declaration {qid} missing from receipt")
            continue
        rinfo = rec_decls[qid]
        if entry["module"] != rinfo["module"] or entry["kind"] != rinfo["kind"] or sorted(entry["axioms"]) != rinfo["axioms"]:
            errors.append(f"Layer A: Manifest metadata mismatch for {qid}")
        if qid not in parsed_source_decls:
            errors.append(f"Layer A: Manifest declaration {qid} not found by source parser")
        else:
            p_mod, p_kind, p_line = parsed_source_decls[qid]
            if (p_mod, p_kind, p_line) != (entry["module"], entry["kind"], entry["line"]):
                errors.append(
                    f"Layer A: Source parser mismatch for {qid}: parsed {(p_mod, p_kind, p_line)} != manifest {(entry['module'], entry['kind'], entry['line'])}"
                )
        lines = file_lines_cache.get(entry["file"], [])
        lno = entry["line"]
        if not (1 <= lno <= len(lines)):
            errors.append(f"Layer A: Line {lno} out of range in {entry['file']} for {qid}")
            continue
        line_text = lines[lno - 1]
        short = qid.split(".")[-1]
        if entry["kind"] not in line_text or short not in line_text:
            errors.append(f"Layer A: Line {lno} in {entry['file']} does not match {entry['kind']} {short}: {line_text!r}")

    if len(seen_ids) != len(rec_decls):
        errors.append(f"Layer A: Declaration count mismatch (manifest={len(seen_ids)}, receipt={len(rec_decls)})")
    untracked = sorted(set(parsed_source_decls.keys()) - seen_ids)
    if untracked:
        errors.append(f"Layer A: Parsed Lean declarations absent from manifest: {untracked[:5]}")

    # Verify all external cited Becoming.* / OpenOntology.* anchors on disk
    ext_anchors = manifest.get("external_anchors", [])
    if not isinstance(ext_anchors, list) or not ext_anchors:
        errors.append("Layer A: Manifest external_anchors must be a non-empty list")
    for ext in ext_anchors:
        fpath = root / ext["file"]
        if not fpath.is_file():
            errors.append(f"Layer A: Missing external anchor file {ext['file']} for {ext['qualified_id']}")
            continue
        lines = fpath.read_text(encoding="utf-8").splitlines()
        lno = ext["line"]
        if not (1 <= lno <= len(lines)):
            if not gate_mode:
                errors.append(f"Layer A: External anchor line {lno} out of range in {ext['file']}")
                continue
        at_line, found_lines = paperkit_lean.find_decl(lines, ext["kind"], ext["qualified_id"], lno)
        if not at_line:
            if not found_lines:
                errors.append(f"Layer A: External anchor {ext['qualified_id']} not found in {ext['file']}")
            elif gate_mode:
                if notices is not None:
                    notices.append(
                        f"External anchor {ext['qualified_id']} shifted in {ext['file']}: {lno} -> {found_lines}"
                    )
            else:
                errors.append(f"Layer A: External anchor {ext['qualified_id']} mismatch at {ext['file']}:{lno}")

    # Verify MC3 freeze SHA, recomputed verdicts, and git commit blob bindings
    emp = manifest["mc3_empirical"]
    freeze_path = root / emp["freeze_spec_path"]
    results_path = root / emp["results_path"]
    if not freeze_path.is_file() or not results_path.is_file():
        errors.append("Layer A: Missing MC3 FREEZE-SPEC.json or results.json")
    else:
        actual_freeze_sha = hashlib.sha256(freeze_path.read_bytes()).hexdigest()
        lab_data = json.loads(results_path.read_text(encoding="utf-8"))
        if actual_freeze_sha != emp["freeze_spec_sha256"] or lab_data.get("freeze_spec_sha256") != actual_freeze_sha:
            errors.append("Layer A: MC3 FREEZE-SPEC SHA-256 mismatch")
        if lab_data.get("prediction_verdicts") != emp["verdicts"]:
            errors.append("Layer A: MC3 prediction verdicts mismatch between manifest and results.json")
        recomputed = recompute_mc3_verdicts(lab_data)
        stored_pairs = [{"id": v["id"], "pass": bool(v["pass"])} for v in lab_data.get("prediction_verdicts", [])]
        if recomputed != stored_pairs:
            errors.append("Layer A: Recomputed MC3 verdicts from raw lookup grids differ from stored prediction_verdicts")
        pass_count = sum(1 for v in recomputed if v["pass"])
        if pass_count != emp["passed"] or len(recomputed) != emp["total"]:
            errors.append(f"Layer A: Recomputed MC3 scoreboard {pass_count}/{len(recomputed)} != manifest {emp['passed']}/{emp['total']}")

    # Verify MC4 freeze SHA, recomputed verdicts, and publication SVG/TeX/PDF artifacts
    emp4 = manifest.get("mc4_empirical", {})
    if not emp4:
        errors.append("Layer A: Manifest missing mc4_empirical block")
    else:
        f4_path = root / emp4["freeze_spec_path"]
        r4_path = root / emp4["results_path"]
        if not f4_path.is_file() or not r4_path.is_file():
            errors.append("Layer A: Missing MC4-FREEZE-SPEC.json or mc4_results.json")
        else:
            sha4 = hashlib.sha256(f4_path.read_bytes()).hexdigest()
            mc4_data = json.loads(r4_path.read_text(encoding="utf-8"))
            if sha4 != emp4["freeze_spec_sha256"] or mc4_data.get("freeze_spec_sha256") != sha4:
                errors.append("Layer A: MC4-FREEZE-SPEC SHA-256 mismatch")
            if mc4_data.get("prediction_verdicts") != emp4["verdicts"]:
                errors.append("Layer A: MC4 prediction verdicts mismatch between manifest and mc4_results.json")
            recomp4 = recompute_mc4_verdicts(mc4_data)
            stored4 = [{"id": v["id"], "pass": bool(v["pass"])} for v in mc4_data.get("prediction_verdicts", [])]
            if recomp4 != stored4:
                errors.append("Layer A: Recomputed MC4 verdicts differ from stored mc4_results.json verdicts")
            p4_count = sum(1 for v in recomp4 if v["pass"])
            if p4_count != emp4["passed"] or len(recomp4) != emp4["total"]:
                errors.append(f"Layer A: Recomputed MC4 scoreboard {p4_count}/{len(recomp4)} != manifest {emp4['passed']}/{emp4['total']}")

    # Verify MC3-R2 freeze SHA and recomputed 7/8 verdicts
    emp_r2 = manifest.get("mc3_r2_empirical", {})
    if not emp_r2:
        errors.append("Layer A: Manifest missing mc3_r2_empirical block")
    else:
        fr2_path = root / emp_r2["freeze_spec_path"]
        rr2_path = root / emp_r2["results_path"]
        if not fr2_path.is_file() or not rr2_path.is_file():
            errors.append("Layer A: Missing MC3-R2 FREEZE-SPEC-R2.json or results_r2.json")
        else:
            sha_r2 = hashlib.sha256(fr2_path.read_bytes()).hexdigest()
            r2_data = json.loads(rr2_path.read_text(encoding="utf-8"))
            if sha_r2 != emp_r2["freeze_spec_sha256"] or r2_data.get("freeze_spec_sha256") != sha_r2:
                errors.append("Layer A: FREEZE-SPEC-R2 SHA-256 mismatch")
            if "verdicts" in emp_r2 and r2_data.get("prediction_verdicts") != emp_r2["verdicts"]:
                errors.append("Layer A: MC3-R2 prediction verdicts mismatch between manifest and results_r2.json")
            recomp_r2 = recompute_mc3_r2_verdicts(r2_data)
            stored_r2 = [{"id": v["id"], "pass": bool(v["pass"])} for v in r2_data.get("prediction_verdicts", [])]
            if recomp_r2 != stored_r2:
                errors.append("Layer A: Recomputed MC3-R2 verdicts differ from stored results_r2.json verdicts")
            pr2_count = sum(1 for v in recomp_r2 if v["pass"])
            if pr2_count != emp_r2["passed"] or len(recomp_r2) != emp_r2["total"]:
                errors.append(f"Layer A: Recomputed MC3-R2 scoreboard {pr2_count}/{len(recomp_r2)} != manifest {emp_r2['passed']}/{emp_r2['total']}")

    pub_arts = manifest.get("publication_artifacts", [])
    if len(pub_arts) != len(set(pub_arts)) or set(pub_arts) != EXPECTED_PUB_ARTIFACTS:
        errors.append(f"Layer A: Manifest publication_artifacts must be exact 5 unique expected paths (got {pub_arts!r})")
    for rel_art in pub_arts:
        ap = root / rel_art
        if not ap.is_file() or ap.stat().st_size == 0:
            errors.append(f"Layer A: Missing or empty publication artifact {rel_art}")
            continue
        if rel_art.endswith(".svg"):
            try:
                svg_root = ET.fromstring(ap.read_text(encoding="utf-8"))
                if not svg_root.tag.endswith("svg"):
                    errors.append(f"Layer A: Unexpected SVG root tag {svg_root.tag!r} in {rel_art}")
            except ET.ParseError as exc:
                errors.append(f"Layer A: Invalid SVG XML in {rel_art}: {exc}")
        if rel_art.endswith(".pdf"):
            raw_pdf = ap.read_bytes()
            if len(raw_pdf) < 3000 or not raw_pdf.startswith(b"%PDF-") or not raw_pdf.rstrip().endswith(b"%%EOF") or b"/Type /Page" not in raw_pdf:
                errors.append(f"Layer A: Truncated or malformed PDF artifact {rel_art}")
                continue
            if pypdf is None:
                errors.append(f"Layer A: pypdf not installed to validate {rel_art}")
                continue
            try:
                reader = pypdf.PdfReader(str(ap), strict=True)
                if len(reader.pages) < 2:
                    errors.append(f"Layer A: Expected >= 2 PDF pages in {rel_art}, got {len(reader.pages)}")
                else:
                    extracted = "\n".join((page.extract_text() or "") for page in reader.pages)
                    if (
                        "The Universal Grammar of Multi-Level Codes" not in extracted
                        or "Real-World Cross-Domain Empirical Benchmarks" not in extracted
                    ):
                        errors.append(f"Layer A: PDF extracted text missing Paper 6 headings in {rel_art}")
            except Exception as exc:
                errors.append(f"Layer A: Strict pypdf parse failed on {rel_art}: {exc}")

    if not skip_git:
        commits = manifest["mc_provenance"]["commits"]
        full_shas: dict[str, str] = {}
        for label, sha in commits.items():
            proc = subprocess.run(["git", "-C", str(root), "rev-parse", "--verify", sha], capture_output=True, text=True)
            if proc.returncode != 0:
                errors.append(f"Layer A: Git commit {sha} ({label}) not found in {root}")
            else:
                full_shas[label] = proc.stdout.strip()
        for f_k, r_k, forbidden_code in (
            ("mc3_freeze", "mc3_results", "experiments/multi-level-codes-lab/sim_core.py"),
            ("mc3_r2_freeze", "mc3_r2_results", "experiments/multi-level-codes-lab/sim_core_r2.py"),
            ("mc4_freeze", "mc4_results", "experiments/multi-level-codes-lab/mc4_core.py"),
        ):
            if full_shas.get(f_k) and full_shas.get(r_k) and full_shas[f_k] == full_shas[r_k]:
                errors.append(f"Layer A: {f_k} commit must be strictly distinct from {r_k} commit")
            anc = subprocess.run(
                ["git", "-C", str(root), "merge-base", "--is-ancestor", commits[f_k], commits[r_k]],
                capture_output=True,
                text=True,
            )
            if anc.returncode != 0:
                errors.append(f"Layer A: {f_k} commit is not an ancestor of {r_k} commit")
            code_in_freeze = subprocess.run(
                ["git", "-C", str(root), "cat-file", "-e", f"{commits[f_k]}:{forbidden_code}"],
                capture_output=True,
                text=True,
            )
            if code_in_freeze.returncode == 0:
                errors.append(f"Layer A: Implementation {forbidden_code} already exists in freeze commit {commits[f_k]}")
        for commit_key, rel_list in (
            ("mc3_freeze", ["experiments/multi-level-codes-lab/FREEZE-SPEC.json"]),
            (
                "mc3_results",
                [
                    "experiments/multi-level-codes-lab/FREEZE-SPEC.json",
                    "experiments/multi-level-codes-lab/sim_core.py",
                    "experiments/multi-level-codes-lab/results.json",
                    "experiments/multi-level-codes-lab/RESULTS.md",
                ],
            ),
            ("mc3_r2_freeze", ["experiments/multi-level-codes-lab/FREEZE-SPEC-R2.json"]),
            (
                "mc3_r2_results",
                [
                    "experiments/multi-level-codes-lab/FREEZE-SPEC-R2.json",
                    "experiments/multi-level-codes-lab/sim_core_r2.py",
                    "experiments/multi-level-codes-lab/results_r2.json",
                    "experiments/multi-level-codes-lab/RESULTS-R2.md",
                ],
            ),
            ("mc4_freeze", ["experiments/multi-level-codes-lab/MC4-FREEZE-SPEC.json"]),
            (
                "mc4_results",
                [
                    "experiments/multi-level-codes-lab/MC4-FREEZE-SPEC.json",
                    "experiments/multi-level-codes-lab/mc4_core.py",
                    "experiments/multi-level-codes-lab/mc4_results.json",
                    "experiments/multi-level-codes-lab/MC4-RESULTS.md",
                ],
            ),
        ):
            csha = commits[commit_key]
            for rel_p in rel_list:
                disk_blob = git_blob_sha(root, str(root / rel_p), is_disk=True)
                comm_blob = git_blob_sha(root, f"{csha}:{rel_p}", is_disk=False)
                if disk_blob is None or comm_blob is None or disk_blob != comm_blob:
                    errors.append(f"Layer A: Blob mismatch for {rel_p} vs {commit_key} ({csha})")

    return errors


def parse_audit_table(paper_text: str) -> list[dict[str, str]]:
    """Extract 4-column rows from Paper 6's Premise-to-Claim Audit Table (§8)."""
    rows: list[dict[str, str]] = []
    in_section = False
    for line in paper_text.splitlines():
        if re.match(r"^##\s+8\.\s+Premise-to-Claim Audit Table", line):
            in_section = True
            continue
        if in_section and re.match(r"^##\s+\d+\.", line):
            break
        if not in_section:
            continue
        s = line.strip()
        if not s.startswith("|") or s.startswith("|---") or "Qualified ID" in s:
            continue
        parts = [p.strip() for p in s.strip("|").split("|")]
        if len(parts) >= 4:
            rows.append({
                "claim": parts[0],
                "file_line": parts[1].strip("`"),
                "qualified_id": parts[2].strip("`"),
                "scope": parts[3],
            })
    return rows


def check_layer_b(paper_dir: Path, manifest: dict, require_paper: bool) -> tuple[list[str], dict[str, int]]:
    """Validate manuscripts, extended identifier resolution, Audit Table, empirical parity, & Firewall lints."""
    errors: list[str] = []
    stats: dict[str, int] = {}

    paper_path = paper_dir / "paper6-universal-grammar-of-multilevel-codes.md"
    twin_path = paper_dir / "paper6-glyph-kernel-companion.zh.md"
    readme_path = paper_dir / "README.md"
    guide_path = paper_dir / "companion/REFEREE-GUIDE.md"
    audit_log_path = paper_dir / "companion/REFEREE-AUDIT-LOG.md"

    required_files = [readme_path, guide_path]
    if require_paper:
        required_files.extend([paper_path, twin_path, audit_log_path])

    for p in required_files:
        if not p.is_file():
            errors.append(f"Layer B: Missing required file {p}")

    manifest_map = {d["qualified_id"]: d for d in manifest["declarations"]}
    ext_map = {e["qualified_id"]: e for e in manifest.get("external_anchors", [])}
    theorem_ids = {d["qualified_id"] for d in manifest["declarations"] if d["kind"] == "theorem"}

    for p in (paper_path, twin_path, readme_path, guide_path, audit_log_path):
        if not p.is_file():
            continue
        txt = p.read_text(encoding="utf-8")
        stats[p.name + "_words"] = len(txt.split())
        for m in BACKTICK_QUAL_RE.finditer(txt):
            tok = m.group(1)
            if tok not in manifest_map and tok not in KNOWN_MODULE_NAMES and tok not in ext_map:
                errors.append(f"Layer B: Unregistered backticked identifier `{tok}` in {p.name}")

    if paper_path.is_file():
        ptxt = paper_path.read_text(encoding="utf-8")
        rows = parse_audit_table(ptxt)
        stats["audit_table_rows"] = len(rows)
        if not rows:
            errors.append("Layer B: Empty or missing §8 Premise-to-Claim Audit Table in Paper 6")
        covered_theorems: set[str] = set()
        seen_audit_ids: set[str] = set()
        for idx, r in enumerate(rows, 1):
            qid = r["qualified_id"]
            if qid in seen_audit_ids:
                errors.append(f"Layer B: Duplicate Audit Table row for `{qid}` at row {idx}")
                continue
            seen_audit_ids.add(qid)
            if qid not in manifest_map:
                errors.append(f"Layer B: Audit Table row {idx} cites unknown ID `{qid}`")
                continue
            d = manifest_map[qid]
            expected_fl = f"{d['file']}:{d['line']}"
            if r["file_line"] != expected_fl:
                errors.append(f"Layer B: Audit Table row {idx} `{qid}` File:Line {r['file_line']!r} != {expected_fl!r}")
            if len(r["claim"]) < 12:
                errors.append(f"Layer B: Audit Table row {idx} `{qid}` claim too brief ({r['claim']!r})")
            scope_low = r["scope"].lower()
            if "unchecked" in scope_low or "unverified" in scope_low or len(r["scope"]) < 12:
                errors.append(f"Layer B: Audit Table row {idx} `{qid}` has invalid premise/axiom column ({r['scope']!r})")
            if d["axioms"] == []:
                if "0 axioms" not in scope_low and "[]" not in scope_low:
                    errors.append(f"Layer B: Audit Table row {idx} `{qid}` omits `0 axioms`/`[]` attribution")
            else:
                missing_axs = [ax for ax in d["axioms"] if ax.lower() not in scope_low]
                if missing_axs:
                    errors.append(f"Layer B: Audit Table row {idx} `{qid}` omits required axioms {missing_axs}")
            if d["kind"] == "theorem":
                covered_theorems.add(qid)
        if rows and len(rows) != len(theorem_ids):
            errors.append(f"Layer B: Audit Table row count {len(rows)} != verified theorem count {len(theorem_ids)}")
        missing_thms = sorted(theorem_ids - covered_theorems)
        if missing_thms:
            errors.append(f"Layer B: Audit Table omits {len(missing_thms)} verified theorems: {missing_thms[:5]}")
        stats["covered_theorems"] = len(covered_theorems)

        total_thms = manifest["generated_from_receipt"]["total_theorems"]
        total_decls = manifest["generated_from_receipt"]["total_declarations"]
        if str(total_thms) not in ptxt or str(total_decls) not in ptxt:
            errors.append(f"Layer B: Paper 6 missing verified totals ({total_thms} theorems / {total_decls} decls)")

        # Extract Abstract, §6, and §7 so localized edits cannot be masked elsewhere in the manuscript
        abs_m = re.search(r"^##\s+Abstract\b(.*?)(?=^##\s+1\.)", ptxt, re.M | re.S)
        sec6_m = re.search(r"^##\s+6\.\s+Pre-Registered Empirical Suites\b(.*?)(?=^##\s+7\.)", ptxt, re.M | re.S)
        sec7_m = re.search(r"^##\s+7\.\s+Real-World Cross-Domain Empirical Benchmarks\b(.*?)(?=^##\s+8\.)", ptxt, re.M | re.S)

        if not abs_m:
            errors.append("Layer B: Paper 6 missing ## Abstract section")
        else:
            abs_txt = abs_m.group(1)
            for ctx_pat, desc in (
                (r"P-B1[^\n]*0\.2037", "Abstract P-B1 0.2037"),
                (r"P-B2[^\n]*0\.0648", "Abstract P-B2 0.0648"),
                (r"P-B4[^\n]*1\.0000", "Abstract P-B4 1.0000"),
                (r"P-B5[^\n]*0\.1444[^\n]*0\.2148", "Abstract P-B5 0.1444 & 0.2148"),
                (r"P-C4[^\n]*0\.027511", "Abstract P-C4 0.027511"),
                (r"96\.03%", "Abstract P-R1 96.03%"),
                (r"0\.5510", "Abstract P-R2 0.5510"),
                (r"31\.07x", "Abstract P-R2 31.07x"),
            ):
                if not re.search(ctx_pat, abs_txt):
                    errors.append(f"Layer B: Abstract contextual check failed for {desc}")

        if not sec6_m:
            errors.append("Layer B: Paper 6 missing ## 6. Pre-Registered Empirical Suites section")
        else:
            sec6_txt = sec6_m.group(1)
            for mc3_pat, mc3_desc in (
                (r"\|\s*`P-A1\.\.A3`\s*\|\s*\*\*3/3 PASS\*\*", "§6 MC3 P-A1..A3 verdict"),
                (r"\|\s*`P-B1,\s*P-B2`\s*\|\s*\*\*FAIL\*\*", "§6 MC3 P-B1/P-B2 verdict"),
                (r"\|\s*`P-C1`\s*\|\s*\*\*PASS\*\*", "§6 MC3 P-C1 verdict"),
                (r"\|\s*`P-C2,\s*P-C3`\s*\|\s*\*\*FAIL\*\*", "§6 MC3 P-C2/P-C3 verdict"),
            ):
                if not re.search(mc3_pat, sec6_txt):
                    errors.append(f"Layer B: Missing or flipped {mc3_desc}")
            for mc4_pat, mc4_desc in (
                (r"\*\*`P-B4`\s+PASS\*\*", "§6.2 P-B4 PASS"),
                (r"\*\*`P-B5`\s+FAILS?\*\*", "§6.2 P-B5 FAIL"),
                (r"\*\*`P-C4`\s+FAILS?\*\*", "§6.2 P-C4 FAIL"),
                (r"\*\*`P-C5`\s+PASS\*\*", "§6.2 P-C5 PASS"),
            ):
                if not re.search(mc4_pat, sec6_txt):
                    errors.append(f"Layer B: Missing or flipped {mc4_desc}")
            for forbid_pat, forbid_desc in (
                (r"\*\*`P-B4`\s+FAILS?\*\*", "§6.2 flipped P-B4 FAIL"),
                (r"\*\*`P-B5`\s+PASS\*\*", "§6.2 flipped P-B5 PASS"),
                (r"\*\*`P-C4`\s+PASS\*\*", "§6.2 flipped P-C4 PASS"),
                (r"\*\*`P-C5`\s+FAILS?\*\*", "§6.2 flipped P-C5 FAIL"),
            ):
                if re.search(forbid_pat, sec6_txt):
                    errors.append(f"Layer B: Detected contradiction {forbid_desc}")

        if not sec7_m:
            errors.append("Layer B: Paper 6 missing ## 7. Real-World Cross-Domain Empirical Benchmarks section")
        else:
            sec7_txt = sec7_m.group(1)
            for pid, expected_verdict in (
                ("P-R1", "FAIL"),
                ("P-R2", "PASS"),
                ("P-R3", "PASS"),
                ("P-R4", "FAIL"),
            ):
                row_re = re.compile(rf"\|\s*\*\*`[^`]*`\s*\(`{pid}`\)\*\*.*?\|\s*\*\*{expected_verdict}\b")
                if not row_re.search(sec7_txt):
                    errors.append(f"Layer B: Paper 6 §7 table missing or flipped verdict for `{pid}` (expected {expected_verdict})")

        if "0.2056" in ptxt:
            errors.append("Layer B: Paper 6 contains stale uncovered control value 0.2056 (expected 0.2148)")
        if re.search(r"9\s*/\s*9\s+PASS|all\s+9\s+predictions\s+passed|8\s*/\s*8\s+PASS", ptxt, re.I):
            errors.append("Layer B: Paper 6 misreports 5/9, 7/8, or 4/8 empirical scoreboard")
        for req_tok in ("5 / 9", "7 / 8", "4 / 8", "P-B1", "P-B2", "P-C2", "P-C3", "P-C2-4", "P-B4", "P-B5", "P-C4", "P-C5", "P-R1", "P-R2", "P-R3", "P-R4", "symbol_optimality_never_entails_worth"):
            if req_tok not in ptxt and req_tok.replace(" / ", "/") not in ptxt:
                errors.append(f"Layer B: Paper 6 missing required Rule-2 / Firewall-2 marker {req_tok!r}")
        for lit in REQUIRED_EMPIRICAL_LITERALS + REQUIRED_MC3_R2_LITERALS + REQUIRED_MC4_LITERALS:
            if lit not in ptxt:
                errors.append(f"Layer B: Paper 6 missing verified MC3/MC3-R2/MC4 empirical literal {lit!r}")
        if re.search(r"\bproves\s+(?:cultural|moral|normative)\s+superiority\b", ptxt, re.I):
            errors.append("Layer B: Paper 6 syntactic Firewall-2 violation detected")

    if twin_path.is_file():
        ttxt = twin_path.read_text(encoding="utf-8")
        for pid, expected_verdict in (
            ("P-B4", "PASS"),
            ("P-B5", "FAIL"),
            ("P-C4", "FAIL"),
            ("P-C5", "PASS"),
            ("P-R1", "FAIL"),
            ("P-R2", "PASS"),
            ("P-R3", "PASS"),
            ("P-R4", "FAIL"),
        ):
            if not re.search(rf"\|\s*\*\*`{pid}`[^|]*\|\s*\*\*{expected_verdict}\*\*", ttxt):
                errors.append(f"Layer B: Glyph twin table missing or flipped verdict for `{pid}` (expected {expected_verdict})")
        if re.search(r"9\s*/\s*9\s+PASS|8\s*/\s*8\s+PASS", ttxt, re.I):
            errors.append("Layer B: Glyph twin misreports 5/9 or 4/8 empirical scoreboard")
        for req_tok in ("5/9", "7/8", "4/8", "P-B1", "P-B2", "P-C2", "P-C3", "P-C2-4", "P-B4", "P-B5", "P-C4", "P-C5", "P-R1", "P-R2", "P-R3", "P-R4", "symbol_optimality_never_entails_worth"):
            if req_tok not in ttxt and req_tok.replace("/", " / ") not in ttxt:
                errors.append(f"Layer B: Glyph twin missing required Rule-2 / Firewall-2 marker {req_tok!r}")
        for lit in REQUIRED_EMPIRICAL_LITERALS + REQUIRED_MC3_R2_LITERALS + REQUIRED_MC4_LITERALS:
            if lit not in ttxt:
                errors.append(f"Layer B: Glyph twin missing verified MC3/MC3-R2/MC4 empirical literal {lit!r}")
        if "0.2056" in ttxt:
            errors.append("Layer B: Glyph twin contains stale uncovered control value 0.2056 (expected 0.2148)")

    return errors, stats


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Paper 6 claims against Lean receipts and MC3 lab results.")
    default_root = Path(__file__).resolve().parents[3]
    parser.add_argument("--root", type=Path, default=default_root, help="Repository or worktree root")
    parser.add_argument("--require-paper", action="store_true", help="Fail if English paper, Chinese twin, or audit log is absent")
    parser.add_argument("--skip-git", action="store_true", help="Skip git commit ancestry and blob checks")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--strict-lines", action="store_true", help="Require exact line numbers (default).")
    mode.add_argument("--gate", action="store_true", help="Allow shifted external-anchor lines with notice.")
    args = parser.parse_args()

    root = args.root.resolve()
    paper_dir = root / "papers/multilevel-optimal-codes"
    manifest_path = paper_dir / "companion/CITATION-MANIFEST.json"
    if not manifest_path.is_file():
        print(json.dumps({"status": "failed", "error": f"Missing {manifest_path}"}))
        return 1

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    notices: list[str] = []
    err_a = check_layer_a(root, manifest, skip_git=args.skip_git, gate_mode=args.gate, notices=notices)
    err_b, stats = check_layer_b(paper_dir, manifest, require_paper=args.require_paper)

    all_errors = err_a + err_b
    out = {
        "status": "passed" if not all_errors else "failed",
        "python_optimize": not __debug__,
        "verification_scope": "receipt_and_source_reconciliation_plus_mc3_blob_replay",
        "firewall_lint_note": "syntactic_marker_and_literal_lint_only",
        "layer_a_errors": len(err_a),
        "layer_b_errors": len(err_b),
        "declarations_verified": len(manifest["declarations"]),
        "external_anchors_verified": len(manifest.get("external_anchors", [])),
        "citations_verified": len(manifest["declarations"]) + len(manifest.get("external_anchors", [])),
        "notices": notices,
        "mc3_scoreboard": f"{manifest['mc3_empirical']['passed']}/{manifest['mc3_empirical']['total']}",
        "mc3_r2_scoreboard": f"{manifest['mc3_r2_empirical']['passed']}/{manifest['mc3_r2_empirical']['total']}",
        "mc4_scoreboard": f"{manifest['mc4_empirical']['passed']}/{manifest['mc4_empirical']['total']}",
        "stats": stats,
        "errors": all_errors,
    }
    print(json.dumps(out, indent=2))
    return 0 if not all_errors else 1


if __name__ == "__main__":
    raise SystemExit(main())
