#!/usr/bin/env python3
"""Unified Row LD1+LD2+LD3 verifier: static hygiene, single-threaded (-j1) Lean 4.30.0-rc2 build, 0-axiom audit, and tamper suite."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
PACKAGE = "LivingLanguageDynamics"
ROW_ID = "LD1"
RECEIPT_FILE = HERE / "living-language-dynamics-verification.json"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PATH_LEAK = "/" + "Users" + "/"

SCOPE = (
    "LivingLanguageDynamics (Unified Rows LD1+LD2+LD3, 0-axiom Init-only L1 constructive package): "
    "formalizes diachronic living-language dynamics and open provisional morphism 如 (unmapped_yet in "
    "daoli-glyph-dag.json), Route A discovery loop (疑·试·竟·虽/却), Route B phase-arrow kinematics "
    "(未·待·渐·顿·兆·迹), their coupled engine, parameter-general four insights, perspective-shift "
    "operators (我/己·汝/你·他/彼·主/客), and final wisdom candidates (礼·忍·刚·庸) across nine submodules "
    "importing only Init and Becoming.Kernel.*: "
    "(1) OpenAnalogyRu: four faces of 如 (如同 LaxAnalogy + VSimulation transfer, forced-K4 refutation, "
    "例如 WitnessAnchor refinement, 如果 counterfactual isolation, 如何 pathQuery), diagonal impossibility "
    "(analogy_closure_diagonal_obstruction), single canonical ltBool* helper, plus 验 ⊭ / 独 ⊭; "
    "(2) DiachronicDrift: SlotDisjointAt/LosslessAt, chunking compression advantage, semi-transparent "
    "drift collision, and SEVERED T2 drain vs ReversibleChunk bounded by unfreeze_overhead_wall; "
    "(3) CoLexicalization: AnchorStep preservation, three-way diachronic separation, arbiter-free "
    "counterexample splitBy, delayed_counterexample_breaches_horizon, plus 验 ⊭ / 独 ⊭; "
    "(4) DiscoveryLoop: Doubtful fiber split vs negation (doubt_is_not_negation), premature closure "
    "refutation, bounded informative probing vs blind drain, DefeasibleRule override, surprise "
    "refinement and rank stabilization, self-oracle diagonal obstruction, plus 验 ⊭ / 独 ⊭; "
    "(5) PhaseArrow: NotYetAt temporal openness, gated wait horizon, gradual vs abrupt collapse, "
    "precursor intervention, monotonic scar hysteresis, plus 验 ⊭ / 独 ⊭; "
    "(6) CoupledEngine: precursor_triggers_doubt_before_flip, proactive scar-free vs reactive scarred "
    "adaptation, probe_delay_beyond_lead_forces_scar, plus 验 ⊭ / 独 ⊭; "
    "(7) FourInsightsGeneral: parameter-general 兆↔疑 duality/anti-flattening, surface-equal/"
    "history-split fragility, competing_clocks_exact_threshold, double-open 如×未 pillar, plus 验 ⊭ / 独 ⊭; "
    "(8) PerspectiveShift: self-only blindness to third-party scars, dialogue counterpart witness, "
    "revocable delegation vs irrevocable capture, role-swap break, plus 验 ⊭ / 独 ⊭; "
    "(9) WisdomCandidates: mutual yield (礼), brittle rigidity (刚) vs elastic tolerance (忍) and "
    "overload rupture, moderate recurrent corridor (庸) vs extreme overshoot, plus 验 ⊭ / 独 ⊭. "
    "Not proved and outside this package (Rule 2 limitations): empirical correspondence between "
    "discrete analogy/drift/discovery/phase/perspective/stress models and historical corpora, "
    "biological resilience curves, neural grokking, or deployed LLM logs; eternal freedom from hidden "
    "FiberSplit, surprise, scars, or rupture from finite observation prefixes "
    "(NEVER_CERTIFIED_BY_FINITE_LOGS); or deriving normative duties from dynamical viability."
)

MODULES = [
    ("LivingLanguageDynamics.OpenAnalogyRu", "living-language-dynamics/LivingLanguageDynamics/OpenAnalogyRu.lean"),
    ("LivingLanguageDynamics.DiachronicDrift", "living-language-dynamics/LivingLanguageDynamics/DiachronicDrift.lean"),
    ("LivingLanguageDynamics.CoLexicalization", "living-language-dynamics/LivingLanguageDynamics/CoLexicalization.lean"),
    ("LivingLanguageDynamics.DiscoveryLoop", "living-language-dynamics/LivingLanguageDynamics/DiscoveryLoop.lean"),
    ("LivingLanguageDynamics.PhaseArrow", "living-language-dynamics/LivingLanguageDynamics/PhaseArrow.lean"),
    ("LivingLanguageDynamics.CoupledEngine", "living-language-dynamics/LivingLanguageDynamics/CoupledEngine.lean"),
    ("LivingLanguageDynamics.FourInsightsGeneral", "living-language-dynamics/LivingLanguageDynamics/FourInsightsGeneral.lean"),
    ("LivingLanguageDynamics.PerspectiveShift", "living-language-dynamics/LivingLanguageDynamics/PerspectiveShift.lean"),
    ("LivingLanguageDynamics.WisdomCandidates", "living-language-dynamics/LivingLanguageDynamics/WisdomCandidates.lean"),
    ("LivingLanguageDynamics", "living-language-dynamics/LivingLanguageDynamics.lean"),
]

ALLOWED_IMPORTS = frozenset({
    "Init",
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.Enriched",
    "Becoming.Kernel.Diagonal",
    "Becoming.Kernel.FiniteCounting",
    "LivingLanguageDynamics.OpenAnalogyRu",
    "LivingLanguageDynamics.DiachronicDrift",
    "LivingLanguageDynamics.CoLexicalization",
    "LivingLanguageDynamics.DiscoveryLoop",
    "LivingLanguageDynamics.PhaseArrow",
    "LivingLanguageDynamics.CoupledEngine",
    "LivingLanguageDynamics.FourInsightsGeneral",
    "LivingLanguageDynamics.PerspectiveShift",
    "LivingLanguageDynamics.WisdomCandidates",
})

REQUIRED_HEADLINE_THEOREMS = (
    "LivingLanguageDynamics.OpenAnalogyRu.verified_analogy_transfers_gfp",
    "LivingLanguageDynamics.OpenAnalogyRu.forced_k4_closure_breaks_transfer",
    "LivingLanguageDynamics.OpenAnalogyRu.analogy_forced_k4_refutes_sound_cert",
    "LivingLanguageDynamics.OpenAnalogyRu.analogy_refinement_stabilizes_within_rank",
    "LivingLanguageDynamics.OpenAnalogyRu.counterfactual_preserves_actual_isolation",
    "LivingLanguageDynamics.OpenAnalogyRu.entity_naming_does_not_decide_pathQuery",
    "LivingLanguageDynamics.OpenAnalogyRu.analogy_closure_diagonal_obstruction",
    "LivingLanguageDynamics.OpenAnalogyRu.finite_liru_never_certifies_total_analogy",
    "LivingLanguageDynamics.OpenAnalogyRu.ru_analogy_dynamics_not_entails_normative",
    "LivingLanguageDynamics.DiachronicDrift.slotDisjointAt_iff_losslessAt",
    "LivingLanguageDynamics.DiachronicDrift.chunking_strictly_lowers_ifaceDraw",
    "LivingLanguageDynamics.DiachronicDrift.compositional_over_reserve_vs_chunked_viable",
    "LivingLanguageDynamics.DiachronicDrift.t0_slotDisjoint_holds",
    "LivingLanguageDynamics.DiachronicDrift.t1_drift_refutes_closed_cert",
    "LivingLanguageDynamics.DiachronicDrift.irreversible_chunk_drains_after_shift",
    "LivingLanguageDynamics.DiachronicDrift.reversible_chunk_survives_shift",
    "LivingLanguageDynamics.DiachronicDrift.unfreeze_overhead_wall",
    "LivingLanguageDynamics.CoLexicalization.anchorStep_preserves_exactSummary",
    "LivingLanguageDynamics.CoLexicalization.frozen_lexicon_suffocates_under_shift",
    "LivingLanguageDynamics.CoLexicalization.unanchored_drift_breaks_alignment_and_drains",
    "LivingLanguageDynamics.CoLexicalization.counterexample_split_is_arbiter_free",
    "LivingLanguageDynamics.CoLexicalization.forced_splitBy_eliminates_collision_and_preserves_anchor",
    "LivingLanguageDynamics.CoLexicalization.anchored_overlay_splitBy_viable",
    "LivingLanguageDynamics.CoLexicalization.delayed_counterexample_breaches_horizon",
    "LivingLanguageDynamics.CoLexicalization.colex_finite_agreement_never_certifies_alignment",
    "LivingLanguageDynamics.CoLexicalization.colex_dynamics_not_entails_normative_unity",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.doubt_is_not_negation",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.premature_closure_refutes_sound_cert",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.suspension_preserves_settled_safety",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.bounded_probe_resolves_doubt_within_headroom",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.probe_headroom_wall",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.uninformative_probe_drains_without_resolving",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.monotonic_implication_breaks_under_exception",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.concessive_override_consistent_and_separates",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.surprise_triggers_rule_refinement",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.discovery_cycle_stabilizes_within_rank",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.discovery_self_oracle_diagonal_obstruction",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.finite_trials_never_certify_no_surprise",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.discovery_dynamics_not_entails_normative",
    "DiscoveryAndPhaseOperators.PhaseArrow.notYet_strictly_weaker_than_never",
    "DiscoveryAndPhaseOperators.PhaseArrow.gated_wait_succeeds_before_depletion",
    "DiscoveryAndPhaseOperators.PhaseArrow.late_readiness_breaches_wait_horizon",
    "DiscoveryAndPhaseOperators.PhaseArrow.gradual_accumulation_invariant_below_threshold",
    "DiscoveryAndPhaseOperators.PhaseArrow.abrupt_phase_flip_at_threshold",
    "DiscoveryAndPhaseOperators.PhaseArrow.precursor_window_enables_intervention",
    "DiscoveryAndPhaseOperators.PhaseArrow.missing_precursor_or_insufficient_lead_collapses",
    "DiscoveryAndPhaseOperators.PhaseArrow.scar_monotone_along_reach",
    "DiscoveryAndPhaseOperators.PhaseArrow.surface_restoration_does_not_erase_trace",
    "DiscoveryAndPhaseOperators.PhaseArrow.calm_prefix_never_certifies_no_phase_flip",
    "DiscoveryAndPhaseOperators.PhaseArrow.phase_arrow_dynamics_not_entails_normative",
    "DiscoveryAndPhaseOperators.CoupledEngine.precursor_triggers_doubt_before_flip",
    "DiscoveryAndPhaseOperators.CoupledEngine.proactive_probe_avoids_scar_and_survives",
    "DiscoveryAndPhaseOperators.CoupledEngine.reactive_surprise_refines_with_irreversible_scar",
    "DiscoveryAndPhaseOperators.CoupledEngine.proactive_vs_reactive_scar_separation",
    "DiscoveryAndPhaseOperators.CoupledEngine.probe_delay_beyond_lead_forces_scar",
    "DiscoveryAndPhaseOperators.CoupledEngine.coupled_finite_calm_never_certifies_safety",
    "DiscoveryAndPhaseOperators.CoupledEngine.coupled_engine_not_entails_normative",
    "OpenOperatorsFullPicture.FourInsightsGeneral.precursor_implies_coarse_doubt",
    "OpenOperatorsFullPicture.FourInsightsGeneral.flattening_doubt_blinds_precursor",
    "OpenOperatorsFullPicture.FourInsightsGeneral.residual_channel_restores_precursor_separation",
    "OpenOperatorsFullPicture.FourInsightsGeneral.future_accuracy_blind_to_scar_bifurcation",
    "OpenOperatorsFullPicture.FourInsightsGeneral.scar_strictly_lowers_secondary_threshold",
    "OpenOperatorsFullPicture.FourInsightsGeneral.competing_clocks_exact_threshold",
    "OpenOperatorsFullPicture.FourInsightsGeneral.closing_either_ru_or_wei_refutes_soundness",
    "OpenOperatorsFullPicture.FourInsightsGeneral.double_open_ru_wei_preserves_soundness",
    "OpenOperatorsFullPicture.FourInsightsGeneral.four_insights_finite_prefix_undecided",
    "OpenOperatorsFullPicture.FourInsightsGeneral.four_insights_not_entails_normative",
    "OpenOperatorsFullPicture.PerspectiveShift.self_only_readout_blind_to_thirdParty_scar",
    "OpenOperatorsFullPicture.PerspectiveShift.dialogue_counterpart_exposes_self_blindspot",
    "OpenOperatorsFullPicture.PerspectiveShift.revocable_delegation_preserves_principal_horizon",
    "OpenOperatorsFullPicture.PerspectiveShift.irrevocable_capture_drains_principal_and_scars_thirdParty",
    "OpenOperatorsFullPicture.PerspectiveShift.asymmetric_scar_dumping_fails_role_swap",
    "OpenOperatorsFullPicture.PerspectiveShift.perspective_finite_harmony_never_certifies_no_external_scar",
    "OpenOperatorsFullPicture.PerspectiveShift.perspective_dynamics_not_entails_normative",
    "OpenOperatorsFullPicture.WisdomCandidates.li_mutual_yield_preserves_corridor",
    "OpenOperatorsFullPicture.WisdomCandidates.li_unilateral_overreach_collapses_corridor",
    "OpenOperatorsFullPicture.WisdomCandidates.gang_zero_yield_snaps_above_rigid_cap",
    "OpenOperatorsFullPicture.WisdomCandidates.ren_elastic_window_absorbs_transient_overload",
    "OpenOperatorsFullPicture.WisdomCandidates.ren_overload_beyond_slack_collapses",
    "OpenOperatorsFullPicture.WisdomCandidates.yong_moderate_step_stays_in_band_forever",
    "OpenOperatorsFullPicture.WisdomCandidates.extreme_step_overshoots_band_wall",
    "OpenOperatorsFullPicture.WisdomCandidates.wisdom_candidates_finite_calm_never_certifies_eternal_margin",
    "OpenOperatorsFullPicture.WisdomCandidates.wisdom_candidates_dynamics_not_entails_normative",
)

MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "price", "prices", "priced", "pricing",
    "market", "markets", "profit", "profits", "revenue", "tax", "taxes", "money",
    "dollar", "dollars", "pay", "pays", "paid", "paying", "payment",
})

FORBIDDEN_ENV_TOKENS = ("sorry", "admit", "native_decide", "private", "unsafe", "partial", "opaque")
AXIOM_DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+", re.M)
HEADER_IMPORT_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)\s*$")
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|inductive|structure)\s+([^\s:(\[{⦃]+)"
)
SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*([A-Za-z0-9_.«»]*)")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.«»]+))?\s*$")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_receipt_sha256(receipt: dict) -> str:
    payload = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    encoded = json.dumps(payload, indent=2, sort_keys=True).encode("utf-8") + b"\n"
    return hashlib.sha256(encoded).hexdigest()


def find_lean_binary() -> str:
    env_lean = os.environ.get("LEAN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    toolchain_bin = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if toolchain_bin.is_file():
        return str(toolchain_bin)
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run([elan, "which", "lean"], capture_output=True, text=True, check=False)
        if res.returncode == 0 and res.stdout.strip():
            return res.stdout.strip()
    lean = shutil.which("lean")
    if lean:
        return lean
    raise RuntimeError("Could not locate Lean binary")


def find_becoming_olean_dir() -> Path:
    candidates: list[Path] = []
    local_lake = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    candidates.append(local_lake)
    res = subprocess.run(
        ["git", "-C", str(LEAN_ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode == 0 and res.stdout.strip():
        common = Path(res.stdout.strip())
        if not common.is_absolute():
            common = (LEAN_ROOT / common).resolve()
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
        if (
            (cand / "Becoming" / "Kernel" / "Modal.olean").is_file()
            and (cand / "Becoming" / "Kernel" / "Enriched.olean").is_file()
            and (cand / "Becoming" / "Kernel" / "Diagonal.olean").is_file()
            and (cand / "Becoming" / "Kernel" / "FiniteCounting.olean").is_file()
        ):
            return cand
    raise RuntimeError("Could not locate precompiled Becoming/Kernel/*.olean directory")


def find_lean_stdlib_dir(lean_bin: str) -> Path | None:
    bin_path = Path(lean_bin).resolve()
    cand = bin_path.parent.parent / "lib" / "lean"
    if cand.is_dir():
        return cand
    return None


def scan_module(rel_path: str, text: str) -> dict:
    errors: list[str] = []
    if "AI-written" not in text[:1500]:
        errors.append(f"{rel_path}: missing AI-written provenance header")
    if PATH_LEAK in text:
        errors.append(f"{rel_path}: absolute home-directory path leak")
    for tok in FORBIDDEN_ENV_TOKENS:
        if re.search(rf"\b{tok}\b", text):
            errors.append(f"{rel_path}: forbidden token {tok!r}")
    if AXIOM_DECL_RE.search(text):
        errors.append(f"{rel_path}: forbidden axiom declaration")
    if re.search(r"@\[\s*implemented_by\b|\bextern\b|debug\.skipKernelTC", text):
        errors.append(f"{rel_path}: forbidden runtime attribute or kernel bypass")

    all_words = {w.lower() for w in re.findall(r"[A-Za-z]+", text)}
    bad_market = sorted(all_words & MARKET_WORDS)
    if bad_market:
        errors.append(f"{rel_path}: forbidden MARKET_WORDS in source/comments: {bad_market}")

    header_imports: list[str] = []
    scope_stack: list[tuple[str, str]] = []
    authored: dict[str, str] = {}
    theorem_count = 0
    def_count = 0
    type_count = 0

    for line in text.splitlines():
        im = HEADER_IMPORT_RE.match(line)
        if im:
            imp = im.group(1)
            header_imports.append(imp)
            if imp not in ALLOWED_IMPORTS:
                errors.append(f"{rel_path}: disallowed import {imp!r}")
            continue
        ns_m = SCOPE_OPEN_RE.match(line)
        if ns_m:
            scope_stack.append((ns_m.group(1), ns_m.group(2)))
            continue
        end_m = SCOPE_END_RE.match(line)
        if end_m and scope_stack:
            scope_stack.pop()
            continue
        dm = DECL_RE.match(line)
        if dm:
            kind, short = dm.group(1), dm.group(2)
            ns_parts = [name for skind, name in scope_stack if skind == "namespace" and name]
            full = ".".join([*ns_parts, short]) if ns_parts else short
            if "firewall" in full.lower():
                errors.append(f"{rel_path}: forbidden 'firewall' substring in declaration {full!r}")
            authored[full] = kind
            if kind in ("theorem", "lemma"):
                theorem_count += 1
            elif kind in ("def", "abbrev"):
                def_count += 1
            else:
                type_count += 1

    return {
        "errors": errors,
        "header_imports": header_imports,
        "authored": authored,
        "theorem_count": theorem_count,
        "def_count": def_count,
        "type_count": type_count,
    }


def compile_and_audit(
    pkg_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    lean_path_extra: list[Path] | None = None,
) -> dict:
    errors: list[str] = []
    module_records: dict[str, dict] = {}
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0
    total_types = 0
    total_constants = 0

    stdlib_dir = find_lean_stdlib_dir(lean_bin)
    with tempfile.TemporaryDirectory(prefix="ld1_lean_build_") as tmp:
        out_dir = Path(tmp)
        path_parts = [str(out_dir), str(becoming_oleans)]
        if lean_path_extra:
            path_parts.extend(str(p) for p in lean_path_extra)
        if stdlib_dir is not None:
            path_parts.append(str(stdlib_dir))
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(path_parts)
        env["LEAN_NUM_THREADS"] = "1"

        all_authored: list[tuple[str, str, str]] = []
        for mod_name, rel_from_lean_root in MODULES:
            rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
            src_path = pkg_dir / rel_in_pkg
            if not src_path.is_file():
                errors.append(f"Missing source file: {rel_from_lean_root}")
                continue
            text = src_path.read_text(encoding="utf-8")
            scan = scan_module(rel_from_lean_root, text)
            errors.extend(scan["errors"])
            digest = sha256(src_path)
            source_paths[mod_name] = rel_from_lean_root
            source_sha256[mod_name] = digest

            olean_out = out_dir / (mod_name.replace(".", "/") + ".olean")
            olean_out.parent.mkdir(parents=True, exist_ok=True)
            proc = subprocess.run(
                [lean_bin, "-DwarningAsError=true", "-o", str(olean_out), str(src_path)],
                cwd=str(pkg_dir),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0:
                errors.append(
                    f"Lean compile failed for {mod_name}: {proc.stderr.strip() or proc.stdout.strip()}"
                )
            for decl_name, kind in scan["authored"].items():
                all_authored.append((mod_name, decl_name, kind))

            module_records[mod_name] = {
                "file": rel_from_lean_root,
                "sha256": digest,
                "header_imports": scan["header_imports"],
                "authored": {},
                "authored_def_count": scan["def_count"],
                "authored_theorem_count": scan["theorem_count"],
                "authored_type_count": scan["type_count"],
                "kernel_constant_count": 0,
                "union_axioms": [],
            }
            total_thms += scan["theorem_count"]
            total_defs += scan["def_count"]
            total_types += scan["type_count"]

        if not errors and all_authored:
            mod_list_lean = ", ".join(f"`{m}" for m, _ in MODULES)
            audit_driver = f"""import Lean
import LivingLanguageDynamics
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := #[{mod_list_lean}]
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throwError "missing module {{mod}}"
    for (n, cinfo) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        let axs ← liftCoreM <| Lean.collectAxioms n
        let isThm := cinfo matches .thmInfo _
        let row := Json.mkObj [
          ("module", toJson mod.toString),
          ("name", toJson n.toString),
          ("is_theorem", toJson isThm),
          ("is_unsafe", toJson cinfo.isUnsafe),
          ("axioms", toJson (axs.toList.map Name.toString))
        ]
        IO.println ("ENV_ROW " ++ row.compress)
  IO.println "ENV_AUDIT_DONE"
"""
            proc = subprocess.run(
                [lean_bin, "-DwarningAsError=true", "--stdin"],
                input=audit_driver,
                cwd=str(pkg_dir),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0 or "ENV_AUDIT_DONE" not in proc.stdout:
                errors.append(
                    f"Kernel environment audit failed: {proc.stderr.strip() or proc.stdout.strip()}"
                )
            else:
                parsed: dict[str, dict] = {}
                per_mod_counts: dict[str, int] = {m: 0 for m, _ in MODULES}
                for line in proc.stdout.splitlines():
                    if line.startswith("ENV_ROW "):
                        row = json.loads(line[len("ENV_ROW "):])
                        name = row["name"]
                        mod = row["module"]
                        per_mod_counts[mod] = per_mod_counts.get(mod, 0) + 1
                        total_constants += 1
                        if row["is_unsafe"]:
                            errors.append(f"{name} is unsafe")
                        axs = row["axioms"]
                        if axs:
                            errors.append(f"{name} depends on non-empty axioms {axs}")
                        parsed[name] = row

                for mod_name, count in per_mod_counts.items():
                    module_records[mod_name]["kernel_constant_count"] = count

                for mod_name, decl_name, kind in all_authored:
                    if decl_name not in parsed:
                        errors.append(f"Missing kernel environment entry for {decl_name}")
                        continue
                    row = parsed[decl_name]
                    module_records[mod_name]["authored"][decl_name] = {
                        "axioms": row["axioms"],
                        "kind": kind,
                    }

                for req_thm in REQUIRED_HEADLINE_THEOREMS:
                    if req_thm not in parsed:
                        errors.append(f"Missing required headline theorem: {req_thm}")
                    elif not parsed[req_thm]["is_theorem"]:
                        errors.append(f"Required headline declaration is not a theorem: {req_thm}")
                    elif parsed[req_thm]["axioms"]:
                        errors.append(
                            f"Required headline theorem {req_thm} has non-empty axioms: {parsed[req_thm]['axioms']}"
                        )

    return {
        "errors": errors,
        "modules": module_records,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "counts": {
            "module": len(MODULES),
            "theorem": total_thms,
            "def": total_defs,
            "type": total_types,
            "authored_decl": total_thms + total_defs + total_types,
            "kernel_constant": total_constants,
        },
    }


def verify_receipt_file(receipt_path: Path, lean_root: Path | None = None) -> list[str]:
    lean_root = lean_root or LEAN_ROOT
    errors: list[str] = []
    if not receipt_path.is_file():
        return [f"Missing verification receipt: {receipt_path}"]
    try:
        data = json.loads(receipt_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return [f"Unreadable verification receipt: {exc}"]

    if data.get("status") != "passed":
        errors.append(f"Receipt status is not 'passed': {data.get('status')!r}")
    if data.get("allowed_axioms") != []:
        errors.append(f"Receipt allowed_axioms is non-empty: {data.get('allowed_axioms')!r}")

    expected_sha = canonical_receipt_sha256(data)
    if data.get("receipt_sha256") != expected_sha:
        errors.append("Receipt integrity mismatch: receipt_sha256 does not match payload")

    for mod_name, rel in data.get("source_paths", {}).items():
        f = lean_root / rel
        if not f.is_file() or sha256(f) != data.get("source_sha256", {}).get(mod_name):
            errors.append(f"Stale or missing source file for {mod_name}: {rel}")

    authored_all: set[str] = set()
    for mod_entry in data.get("modules", {}).values():
        for decl_name, info in mod_entry.get("authored", {}).items():
            authored_all.add(decl_name)
            if info.get("axioms"):
                errors.append(f"Receipt lists non-empty axioms for {decl_name}")

    for req_thm in REQUIRED_HEADLINE_THEOREMS:
        if req_thm not in authored_all:
            errors.append(f"Receipt missing required headline theorem: {req_thm}")

    return errors


def run_tamper_suite(pkg_dir: Path, lean_bin: str, becoming_oleans: Path) -> dict[str, str]:
    tamper_mod_path = pkg_dir / "test_living_language_dynamics_tampers.py"
    if not tamper_mod_path.is_file():
        return {"tamper_suite_present": "failed: missing test_living_language_dynamics_tampers.py"}
    spec = importlib.util.spec_from_file_location("ld1_tampers", tamper_mod_path)
    if spec is None or spec.loader is None:
        return {"tamper_suite_load": "failed"}
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.run_all_controls(pkg_dir=pkg_dir, lean_bin=lean_bin, becoming_oleans=becoming_oleans)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify LivingLanguageDynamics Lean package (Row LD1).")
    parser.add_argument("--with-tampers", action="store_true", help="Run negative tamper controls.")
    parser.add_argument("--check-only", action="store_true", help="Check existing receipt against disk hashes.")
    args = parser.parse_args()

    if args.check_only:
        errs = verify_receipt_file(RECEIPT_FILE, LEAN_ROOT)
        if errs:
            print(json.dumps({"status": "failed", "errors": errs}, indent=2), file=sys.stderr)
            return 1
        extra_tests: dict[str, str] = {}
        if args.with_tampers:
            lean_bin = find_lean_binary()
            becoming_oleans = find_becoming_olean_dir()
            extra_tests = run_tamper_suite(HERE, lean_bin, becoming_oleans)
            bad = {k: v for k, v in extra_tests.items() if v != "passed"}
            if bad:
                print(json.dumps({"status": "failed", "tamper_failures": bad}, indent=2), file=sys.stderr)
                return 1
        data = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))
        out = {
            "status": data.get("status"),
            "counts": data.get("counts"),
            "receipt_sha256": data.get("receipt_sha256"),
        }
        if extra_tests:
            out["tamper_controls"] = extra_tests
        print(json.dumps(out, indent=2))
        return 0

    lean_bin = find_lean_binary()
    becoming_oleans = find_becoming_olean_dir()
    audit = compile_and_audit(HERE, lean_bin, becoming_oleans)
    if audit["errors"]:
        print(json.dumps({"status": "failed", "errors": audit["errors"]}, indent=2), file=sys.stderr)
        return 1

    tests_map: dict[str, str] = {
        "zero_axiom_audit": "passed",
        "compile_warning_as_error": "passed",
        "market_words_scan": "passed",
        "headline_theorems_present": "passed",
    }
    tampers_checked = False
    if args.with_tampers:
        tampers_checked = True
        tamper_results = run_tamper_suite(HERE, lean_bin, becoming_oleans)
        tests_map.update(tamper_results)
        bad = {k: v for k, v in tamper_results.items() if v != "passed"}
        if bad:
            print(json.dumps({"status": "failed", "tamper_failures": bad}, indent=2), file=sys.stderr)
            return 1

    checker_hashes = {
        "check_living_language_dynamics.py": sha256(HERE / "check_living_language_dynamics.py"),
    }
    tamper_script = HERE / "test_living_language_dynamics_tampers.py"
    if tamper_script.is_file():
        checker_hashes["test_living_language_dynamics_tampers.py"] = sha256(tamper_script)

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "row": ROW_ID,
        "status": "passed",
        "toolchain": TOOLCHAIN,
        "init_only": True,
        "mathlib": False,
        "allowed_axioms": [],
        "allowed_imports": sorted(ALLOWED_IMPORTS),
        "zero_axiom_modules": [m for m, _ in MODULES],
        "required_headline_theorems": list(REQUIRED_HEADLINE_THEOREMS),
        "scope": SCOPE,
        "tampers_checked": tampers_checked,
        "counts": audit["counts"],
        "modules": audit["modules"],
        "source_paths": audit["source_paths"],
        "source_sha256": audit["source_sha256"],
        "checker_files": checker_hashes,
        "tests": tests_map,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
    }
    receipt["receipt_sha256"] = canonical_receipt_sha256(receipt)
    RECEIPT_FILE.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": "passed",
        "counts": audit["counts"],
        "tampers_checked": tampers_checked,
        "tests": tests_map,
        "utc": receipt["utc"],
        "receipt_sha256": receipt["receipt_sha256"],
        "receipt": str(RECEIPT_FILE.relative_to(LEAN_ROOT)),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
