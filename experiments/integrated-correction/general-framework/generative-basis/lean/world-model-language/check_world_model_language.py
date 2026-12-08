#!/usr/bin/env python3
"""Zero-axiom, Init-only verification checker and receipt generator for WorldModelLanguage."""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
from typing import Any


PKG_DIR = pathlib.Path(__file__).resolve().parent
LEAN_DIR = PKG_DIR.parent
RECEIPT_PATH = PKG_DIR / "world-model-language-verification.json"

SCOPE = (
    "WorldModelLanguage (Rows WM1-WM2-WM6-WM8-WM9, 0-axiom constructive L1-L3 package over Init + Becoming.Kernel): "
    "formalizes the World <-> Neural <-> Language map across twelve authored modules plus root barrel: "
    "(1) WorldModelLanguage.MetaPolarity (up/down/pass-through polarity, quotient packaging "
    "vs FiberSplit via exists_sound_package_iff_viable_fiberClosed, guarded oplax viability kernels, "
    "multi-layer handoff option loss, higher-order lift vs scale-condensation non-conflation, "
    "plus finite-prefix and ParamIndep evaluative boundaries); "
    "(2) WorldModelLanguage.NeuralToLanguage (superposition-to-symbol condensation over coherent "
    "Int dictionaries via coherent_sparse_recovers_masks and symbol_condense_exact_iff_fiberClosed, "
    "intersubjective symbol alignment, M > d aliasing FiberSplit witness, dual-timescale concept "
    "birth vs reserve over-fragmentation wall, plus boundary preservation); "
    "(3) WorldModelLanguage.LanguageToLearning (pre-training corpus sediment inheritance via "
    "corpus_only_blind_orbit and world_residual_passthrough_separates, externalized CoT/tape "
    "capacity vs ungrounded symbolic attractor drain, 3-way RLHF/DPO beta regime dual wall and "
    "guarded pass-through rescue, plus closed-loop finite-prefix and ParamIndep boundaries); "
    "(4) WorldModelLanguage.CoLanguage (heterogeneous co-language without co-blindness: "
    "misaligned lexicon vs assimilated consensus zero-gain FiberSplit vs disagreement-triggered "
    "non-possessive complementary split with external residual, cone anti-bloat sandwich, revocable "
    "scaffold against atrophy, IT12 scope-margin lift, plus finite-prefix and ParamIndep boundaries); "
    "(5) WorldModelLanguage.NonlinearDecomposition (EX7_H3 degree-<=2 Walsh zero correlation on "
    "parity3, parity3_degree2_refutes_closed_cert, O(log k) X-meta ParityTree decomposition, and "
    "3-regime discrete grokking phase transition); "
    "(6) WorldModelLanguage.CompressionSlackMinimax (PathResidualSim.comp eliminating epoch_proj1, "
    "ThreeLayerNonExact witness, and quantitative compression_slack_minimax_tradeoff with "
    "tight_compression_slack_witness); "
    "(7) WorldModelLanguage.PerformativeCoadaptation (discrete RRM contraction vs oscillation "
    "via rrm_contraction_converges_to_ps / rrm_supercritical_oscillates, performative stability "
    "vs optimality substrate drain perf_stable_zero_emp_risk_drains_substrate, coupled multi-agent "
    "instability and grounded residual damping rescue, plus performative_prefix_undecided and "
    "performative_dynamics_eval_indep); "
    "(8) WorldModelLanguage.AttentionRoutingICL (discrete simplex self-attention Dobrushin spread "
    "contraction & iterated_pure_attention_rank_collapse -> rank_collapse_induces_closed_blindness, "
    "residual pass-through anti-collapse, ICL context dilution & zero-weight hijack vs "
    "grounded_hard_routing_rescues_icl, plus icl_finite_context_undecided and "
    "attention_icl_eval_indep); "
    "(9) WorldModelLanguage.IncentiveGroundedSignaling (Spence single-crossing separation "
    "spence_separating_iff vs uniform_burden_refutes_separation, universal finite-list "
    "groves_truthful_dominant & bilateral_exchange_ir_eff_ic_deficit_wall, co-fate shared-substrate "
    "truthfulness vs insulated_sender_defects_wall, plus signaling_finite_prefix_undecided and "
    "signaling_dynamics_eval_indep); "
    "(10) WorldModelLanguage.KernelFolding (18 explicit proof-term folds onto Becoming.Kernel.*, "
    "Becoming.ReflexivePrediction, Becoming.FinitePrefixFirewall, Becoming.EvaluativeIndependence, "
    "and Becoming.MultiScaleViability); "
    "(11) WorldModelLanguage.GrokkingScaling (exact integer Welch bound, k-sparse capacity wall, "
    "Z4 data-fraction norm flip, two-timescale crossing + dual regularization wall, signed/RMS "
    "Chebyshev concentration O(1/sqrt(N)), coupled ratio crossing & precursor lead-lag, joint "
    "(d, f) capacity-data phase cone, plus finite_grok_prefix_undecided and grok_phase_eval_indep); "
    "(12) WorldModelLanguage.ParityOrderReduction (arbitrary-d/degree-k Walsh orthogonality, "
    "3rd-order and iterated degree-k Stein slice contraction, 1/d and 1/d^(k-2) dilution walls, "
    "CoT degree-2 order reduction & noise-robust mid-layer Stein-2 oversight, plus "
    "finite_probe_prefix_undecided and parity_eval_indep). "
    "Not proved and outside this package (Rule 2 limitations): continuous measure spaces, "
    "infinite-dimensional activation embeddings, empirical SGD/RLHF/attention training trajectories "
    "or strategic human/LLM equilibria on real networks, circuit depth lower bounds beyond "
    "degree-<=2 Walsh polynomials and binary ParityTree decomposition, eternal closed-loop "
    "certification from finite logs, and derivation of normative commitments from dynamical laws."
)

MODULE_SPECS: list[tuple[str, pathlib.Path]] = [
    ("WorldModelLanguage.MetaPolarity", PKG_DIR / "WorldModelLanguage" / "MetaPolarity.lean"),
    ("WorldModelLanguage.NeuralToLanguage", PKG_DIR / "WorldModelLanguage" / "NeuralToLanguage.lean"),
    ("WorldModelLanguage.LanguageToLearning", PKG_DIR / "WorldModelLanguage" / "LanguageToLearning.lean"),
    ("WorldModelLanguage.CoLanguage", PKG_DIR / "WorldModelLanguage" / "CoLanguage.lean"),
    ("WorldModelLanguage.NonlinearDecomposition", PKG_DIR / "WorldModelLanguage" / "NonlinearDecomposition.lean"),
    ("WorldModelLanguage.CompressionSlackMinimax", PKG_DIR / "WorldModelLanguage" / "CompressionSlackMinimax.lean"),
    ("WorldModelLanguage.PerformativeCoadaptation", PKG_DIR / "WorldModelLanguage" / "PerformativeCoadaptation.lean"),
    ("WorldModelLanguage.AttentionRoutingICL", PKG_DIR / "WorldModelLanguage" / "AttentionRoutingICL.lean"),
    ("WorldModelLanguage.IncentiveGroundedSignaling", PKG_DIR / "WorldModelLanguage" / "IncentiveGroundedSignaling.lean"),
    ("WorldModelLanguage.KernelFolding", PKG_DIR / "WorldModelLanguage" / "KernelFolding.lean"),
    ("WorldModelLanguage.GrokkingScaling", PKG_DIR / "WorldModelLanguage" / "GrokkingScaling.lean"),
    ("WorldModelLanguage.ParityOrderReduction", PKG_DIR / "WorldModelLanguage" / "ParityOrderReduction.lean"),
    ("WorldModelLanguage", PKG_DIR / "WorldModelLanguage.lean"),
]

ALLOWED_IMPORTS = {
    "Init",
    "Becoming.Prelude",
    "Becoming.CoreHelpers",
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.Diagonal",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.FiniteCounting",
    "Becoming.FinitePrefixFirewall",
    "Becoming.EvaluativeIndependence",
    "Becoming.ReflexivePrediction",
    "Becoming.Viability",
    "Becoming.HandoffOptionEntry",
    "Becoming.MultiScaleViability",
    "WorldModelLanguage.MetaPolarity",
    "WorldModelLanguage.NeuralToLanguage",
    "WorldModelLanguage.LanguageToLearning",
    "WorldModelLanguage.CoLanguage",
    "WorldModelLanguage.NonlinearDecomposition",
    "WorldModelLanguage.CompressionSlackMinimax",
    "WorldModelLanguage.PerformativeCoadaptation",
    "WorldModelLanguage.AttentionRoutingICL",
    "WorldModelLanguage.IncentiveGroundedSignaling",
    "WorldModelLanguage.KernelFolding",
    "WorldModelLanguage.GrokkingScaling",
    "WorldModelLanguage.ParityOrderReduction",
}

MARKET_WORDS = (
    "budget",
    "charge",
    "cost",
    "costing",
    "costly",
    "costs",
    "dollar",
    "market",
    "money",
    "pay",
    "price",
    "profit",
    "revenue",
    "tax",
)


def read_toolchain() -> str:
    tc_path = LEAN_DIR / "lean-toolchain"
    if tc_path.exists():
        return tc_path.read_text(encoding="utf-8").strip()
    return "leanprover/lean4:v4.30.0-rc2"


def find_lean_bin(toolchain: str) -> pathlib.Path:
    slug = toolchain.replace("/", "--").replace(":", "---")
    candidate = pathlib.Path.home() / ".elan" / "toolchains" / slug / "bin" / "lean"
    if candidate.exists():
        return candidate
    which = shutil.which("lean")
    if which:
        return pathlib.Path(which)
    raise RuntimeError(f"Could not locate Lean binary for toolchain {toolchain!r}")


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_header_imports(text: str) -> list[str]:
    imports: list[str] = []
    for line in text.splitlines():
        m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", line)
        if m:
            imports.append(m.group(1))
    return imports


def strip_comments_and_strings(text: str) -> str:
    # Remove /- ... -/ block comments (non-nested handling suffices; also strip -- line comments)
    out = re.sub(r"/-[\s\S]*?-/", " ", text)
    out = re.sub(r"--[^\n]*", " ", out)
    out = re.sub(r'"(?:\\.|[^"\\])*"', '""', out)
    return out


def parse_authored_decls(text: str) -> tuple[list[tuple[str, str]], int]:
    """Return ([(qualified_name, kind)], type_count) tracking namespace/end stack."""
    ns_stack: list[str] = []
    decls: list[tuple[str, str]] = []
    type_count = 0
    in_block_comment = 0

    for raw_line in text.splitlines():
        line = raw_line
        # Track block comment nesting roughly so comment lines are skipped
        opens = len(re.findall(r"/-", line))
        closes = len(re.findall(r"-/", line))
        if in_block_comment > 0:
            in_block_comment = max(0, in_block_comment + opens - closes)
            continue
        if opens > closes:
            in_block_comment += opens - closes
            # Only inspect prefix before first /-
            line = line.split("/-", 1)[0]

        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue

        m_decl = re.match(r"^(def|abbrev|theorem)\s+([^\s:(\[{]+)", line)
        if m_decl:
            kind, name = m_decl.group(1), m_decl.group(2)
            full_name = ".".join([*ns_stack, name]) if ns_stack else name
            decls.append((full_name, kind))
            continue

        if re.match(r"^(structure|inductive)\s+([A-Za-z0-9_.]+)\b", line):
            type_count += 1

    return decls, type_count


def static_hygiene_scan(mod_name: str, text: str) -> None:
    if "AI-written" not in text[:1500]:
        raise AssertionError(f"{mod_name}: missing 'AI-written' provenance tag in first 1500 chars")

    home_prefix = "/" + "Users/"
    if home_prefix in text:
        raise AssertionError(f"{mod_name}: leaked local home path prefix")

    stripped = strip_comments_and_strings(text)
    for forbidden in ("sorry", "admit"):
        if re.search(rf"\b{forbidden}\b", stripped):
            raise AssertionError(f"{mod_name}: contains forbidden {forbidden!r}")
    if re.search(r"(?m)^\s*axiom\s+", stripped):
        raise AssertionError(f"{mod_name}: contains custom axiom declaration")
    if re.search(r"@\[\s*(?:implemented_by|extern)\b", stripped):
        raise AssertionError(f"{mod_name}: contains @[implemented_by] or @[extern]")
    if re.search(r"(?m)^\s*private\s+", stripped):
        raise AssertionError(f"{mod_name}: contains forbidden 'private' modifier")
    if re.search(r"(?m)^\s*lemma\s+", stripped):
        raise AssertionError(f"{mod_name}: contains forbidden 'lemma' keyword (use 'theorem')")
    if re.search(r"(?m)^\s*instance\s*:", stripped):
        raise AssertionError(f"{mod_name}: contains unnamed instance")

    decls, _ = parse_authored_decls(text)
    for full_name, _ in decls:
        lower = full_name.lower()
        if "firewall" in lower:
            raise AssertionError(f"{mod_name}: forbidden 'firewall' in decl {full_name}")
        short = full_name.rsplit(".", 1)[-1].lower()
        tokens = set(re.split(r"[^a-z0-9]+", short))
        for mw in MARKET_WORDS:
            if mw in tokens:
                raise AssertionError(f"{mod_name}: forbidden market token {mw!r} in decl {full_name}")


def find_becoming_olean_dir() -> pathlib.Path:
    candidates: list[pathlib.Path] = []
    candidates.append(LEAN_DIR / ".lake" / "build" / "lib" / "lean")
    res = subprocess.run(
        ["git", "-C", str(LEAN_DIR), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode == 0 and res.stdout.strip():
        common = pathlib.Path(res.stdout.strip())
        if not common.is_absolute():
            common = (LEAN_DIR / common).resolve()
        repo_main = common.parent
        candidates.append(
            repo_main
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / ".lake"
            / "build"
            / "lib"
            / "lean"
        )
    for cand in candidates:
        if (cand / "Becoming" / "Kernel" / "Modal.olean").is_file() and (
            cand / "Becoming" / "MultiScaleViability.olean"
        ).is_file():
            return cand
    raise RuntimeError("Could not locate precompiled Becoming .olean directory")


def compile_and_audit(
    lean_bin: pathlib.Path,
    module_texts: dict[str, str],
) -> tuple[dict[str, dict[str, Any]], dict[str, int]]:
    """Compile all modules into a temporary directory and run zero-axiom audits."""
    becoming_dir = find_becoming_olean_dir()
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = pathlib.Path(tmp)
        env = {
            "LEAN_PATH": f"{tmp_path}{os.pathsep}{becoming_dir}",
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        }
        mod_reports: dict[str, dict[str, Any]] = {}
        total_counts = {"def": 0, "theorem": 0, "type": 0}

        for mod_name, orig_path in MODULE_SPECS:
            text = module_texts[mod_name]
            static_hygiene_scan(mod_name, text)
            imports = parse_header_imports(text)
            for imp in imports:
                if imp not in ALLOWED_IMPORTS:
                    raise AssertionError(f"{mod_name}: forbidden import {imp!r}")

            rel_parts = mod_name.split(".")
            src_path = tmp_path.joinpath(*rel_parts[:-1], rel_parts[-1] + ".lean")
            olean_path = tmp_path.joinpath(*rel_parts[:-1], rel_parts[-1] + ".olean")
            src_path.parent.mkdir(parents=True, exist_ok=True)
            src_path.write_text(text, encoding="utf-8")

            res = subprocess.run(
                [str(lean_bin), "-DwarningAsError=true", "-o", str(olean_path), str(src_path)],
                cwd=str(tmp_path),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if res.returncode != 0:
                raise AssertionError(
                    f"{mod_name}: Lean compilation failed (rc={res.returncode}):\n"
                    f"{res.stdout}\n{res.stderr}"
                )

            decls, type_count = parse_authored_decls(text)
            authored: dict[str, dict[str, Any]] = {}
            def_count = 0
            thm_count = 0

            if decls:
                audit_lines = [f"import {mod_name}"] + [
                    f"#print axioms {full_name}" for full_name, _ in decls
                ]
                audit_path = tmp_path / f"_audit_{mod_name.replace('.', '_')}.lean"
                audit_path.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
                ares = subprocess.run(
                    [str(lean_bin), str(audit_path)],
                    cwd=str(tmp_path),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if ares.returncode != 0:
                    raise AssertionError(
                        f"{mod_name}: #print axioms failed:\n{ares.stdout}\n{ares.stderr}"
                    )
                axiom_map: dict[str, list[str]] = {}
                for line in ares.stdout.splitlines():
                    m_zero = re.match(
                        r"^'([^']+)' does not depend on any axioms\s*$", line.strip()
                    )
                    if m_zero:
                        axiom_map[m_zero.group(1)] = []
                        continue
                    m_ax = re.match(
                        r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$", line.strip()
                    )
                    if m_ax:
                        raw_ax = [x.strip() for x in m_ax.group(2).split(",") if x.strip()]
                        axiom_map[m_ax.group(1)] = raw_ax

                for full_name, kind in decls:
                    if full_name not in axiom_map:
                        raise AssertionError(
                            f"{mod_name}: missing #print axioms output for {full_name}"
                        )
                    ax_list = axiom_map[full_name]
                    if ax_list:
                        raise AssertionError(
                            f"{mod_name}: {full_name} uses forbidden axioms {ax_list}"
                        )
                    authored[full_name] = {"axioms": [], "kind": kind}
                    if kind in ("def", "abbrev"):
                        def_count += 1
                    else:
                        thm_count += 1

            rel_file = orig_path.relative_to(LEAN_DIR).as_posix()
            mod_reports[mod_name] = {
                "authored": authored,
                "authored_def_count": def_count,
                "authored_theorem_count": thm_count,
                "authored_type_count": type_count,
                "file": rel_file,
                "header_imports": [imp for imp in imports if imp != "Init"],
                "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                "union_axioms": [],
            }
            total_counts["def"] += def_count
            total_counts["theorem"] += thm_count
            total_counts["type"] += type_count

        return mod_reports, total_counts


def load_module_texts() -> dict[str, str]:
    return {mod_name: path.read_text(encoding="utf-8") for mod_name, path in MODULE_SPECS}


def run_tamper_controls(lean_bin: pathlib.Path) -> dict[str, str]:
    base_texts = load_module_texts()
    results: dict[str, str] = {}

    # 1. Positive control
    compile_and_audit(lean_bin, base_texts)
    results["positive_control"] = "passed"

    tamper_cases: list[tuple[str, str, str]] = [
        (
            "tamper_broken_proof_rejected",
            "WorldModelLanguage.LanguageToLearning",
            "\ntheorem wml_tamper_broken : 1 = 2 := rfl\n",
        ),
        (
            "tamper_custom_axiom_rejected",
            "WorldModelLanguage.LanguageToLearning",
            "\naxiom wml_tamper_axiom : False\n",
        ),
        (
            "tamper_path_leak_rejected",
            "WorldModelLanguage.LanguageToLearning",
            "\n-- " + "/" + "Users/fake/leak\n",
        ),
        (
            "tamper_propext_rejected",
            "WorldModelLanguage.LanguageToLearning",
            "\ntheorem wml_tamper_propext : True = (1 = 1) := propext ⟨fun _ => rfl, fun _ => trivial⟩\n",
        ),
        (
            "tamper_sorry_rejected",
            "WorldModelLanguage.LanguageToLearning",
            "\ntheorem wml_tamper_sorry : False := by sorry\n",
        ),
        (
            "tamper_nonlinear_broken_proof_rejected",
            "WorldModelLanguage.NonlinearDecomposition",
            "\ntheorem wml_nonlinear_tamper_broken : 1 = 2 := rfl\n",
        ),
        (
            "tamper_minimax_broken_proof_rejected",
            "WorldModelLanguage.CompressionSlackMinimax",
            "\ntheorem wml_minimax_tamper_broken : 1 = 2 := rfl\n",
        ),
        (
            "tamper_kernel_folding_broken_proof_rejected",
            "WorldModelLanguage.KernelFolding",
            "\ntheorem wml_folding_tamper_broken : 1 = 2 := rfl\n",
        ),
        (
            "tamper_performative_broken_proof_rejected",
            "WorldModelLanguage.PerformativeCoadaptation",
            "\ntheorem wml_performative_tamper_broken : 1 = 2 := rfl\n",
        ),
        (
            "tamper_attention_icl_broken_proof_rejected",
            "WorldModelLanguage.AttentionRoutingICL",
            "\ntheorem wml_attention_icl_tamper_broken : 1 = 2 := rfl\n",
        ),
        (
            "tamper_signaling_broken_proof_rejected",
            "WorldModelLanguage.IncentiveGroundedSignaling",
            "\ntheorem wml_signaling_tamper_broken : 1 = 2 := rfl\n",
        ),
        (
            "tamper_grokking_scaling_broken_proof_rejected",
            "WorldModelLanguage.GrokkingScaling",
            "\ntheorem wml_grokking_tamper_broken : 1 = 2 := rfl\n",
        ),
        (
            "tamper_parity_order_broken_proof_rejected",
            "WorldModelLanguage.ParityOrderReduction",
            "\ntheorem wml_parity_order_tamper_broken : 1 = 2 := rfl\n",
        ),
    ]

    for test_key, target_mod, injection in tamper_cases:
        mutated = dict(base_texts)
        mutated[target_mod] = mutated[target_mod] + injection
        rejected = False
        try:
            compile_and_audit(lean_bin, mutated)
        except AssertionError:
            rejected = True
        if not rejected:
            raise AssertionError(f"Tamper control {test_key} was NOT rejected!")
        results[test_key] = "passed"

    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-write", action="store_true", help="Do not write JSON receipt.")
    parser.add_argument("--write", action="store_true", help="Write JSON receipt (default).")
    parser.add_argument("--check-only", action="store_true", help="Verify existing receipt without writing.")
    parser.add_argument("--no-tampers", action="store_true", help="Skip tamper suite.")
    parser.add_argument("--with-tampers", action="store_true", help="Run tamper suite (default).")
    args = parser.parse_args()

    toolchain = read_toolchain()
    lean_bin = find_lean_bin(toolchain)
    module_texts = load_module_texts()
    mod_reports, total_counts = compile_and_audit(lean_bin, module_texts)

    tests: dict[str, str] = {
        "compile_warning_as_error": "passed",
        "zero_axiom_audit": "passed",
    }
    tampers_checked = True if args.with_tampers else (not args.no_tampers)
    if tampers_checked:
        tests.update(run_tamper_controls(lean_bin))

    if args.check_only:
        if not RECEIPT_PATH.exists():
            raise AssertionError(f"--check-only requires existing receipt {RECEIPT_PATH}")
        committed = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        if committed.get("status") != "passed":
            raise AssertionError("Committed receipt status != passed")
        if committed.get("scope") != SCOPE:
            raise AssertionError("Committed receipt scope differs from checker SCOPE")
        if committed.get("counts") != total_counts:
            raise AssertionError("Committed receipt counts differ from live counts")
        if committed.get("modules") != mod_reports:
            raise AssertionError("Committed receipt modules differ from live kernel audit")
        if tampers_checked and not committed.get("tampers_checked"):
            raise AssertionError("Committed receipt tampers_checked != True")
        print(
            f"WorldModelLanguage check-only OK: 0 axioms, {total_counts['theorem']} theorems, "
            f"{total_counts['def']} defs, {total_counts['type']} types, "
            f"tampers_checked={tampers_checked}"
        )
        return 0

    receipt: dict[str, Any] = {
        "allowed_axioms": [],
        "checker_files": {
            "check_world_model_language.py": sha256_file(
                PKG_DIR / "check_world_model_language.py"
            ),
            "test_world_model_language_tampers.py": sha256_file(
                PKG_DIR / "test_world_model_language_tampers.py"
            ),
        },
        "counts": total_counts,
        "modules": mod_reports,
        "package": "WorldModelLanguage",
        "row": "WM1-WM2-WM6-WM8-WM9",
        "schema_version": 3,
        "scope": SCOPE,
        "source_paths": {
            mod_name: mod_reports[mod_name]["file"] for mod_name, _ in MODULE_SPECS
        },
        "source_sha256": {
            mod_name: mod_reports[mod_name]["sha256"] for mod_name, _ in MODULE_SPECS
        },
        "status": "passed",
        "tampers_checked": tampers_checked,
        "tests": tests,
        "toolchain": toolchain,
        "utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "zero_axiom_modules": [mod_name for mod_name, _ in MODULE_SPECS],
    }

    if args.write or not args.no_write:
        RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(
        f"WorldModelLanguage verified: 0 axioms, {total_counts['theorem']} theorems, "
        f"{total_counts['def']} defs, {total_counts['type']} types, "
        f"tampers_checked={tampers_checked}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
