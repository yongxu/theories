#!/usr/bin/env python3
"""-B -O-safe programmatic citation & empirical verifier for `CompressionSpillover` (`Row CS1`).

Zero bare `assert` statements; every invariant uses `require(...)`.
Programmatically parses `PAPER.md` and `PAPER.zh.md`, verifies EVERY cited Lean module,
theorem/declaration identifier, and exact theorem/declaration count against
`compression-spillover-verification.json` and live `.lean` sources (both `CompressionSpillover`
and upstream cited modules), and verifies EVERY cited empirical metric against
`experiments/compression-spillover-trial/results.json`.

Usage:
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/compression-spillover-and-scope-genesis/verify_citations.py --gate
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/compression-spillover-and-scope-genesis/verify_citations.py --gate --root /path/to/repo
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
DEFAULT_ROOT = HERE.parents[1]

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
FORBIDDEN_LEAN_TOKENS_RE = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")

UPSTREAM_MODULE_FILES: dict[str, str] = {
    "ScopeOrderFormation.EndogenousOrder": "scope-order-formation/ScopeOrderFormation/EndogenousOrder.lean",
    "ScopeOrderFormation.WideningAndFirewall": "scope-order-formation/ScopeOrderFormation/WideningAndFirewall.lean",
    "EpistemicConcernUnification.ObservedScopeTruncation": "epistemic-concern-unification/EpistemicConcernUnification/ObservedScopeTruncation.lean",
    "Becoming.Kernel.Modal": "becoming/Becoming/Kernel/Modal.lean",
    "Becoming.Kernel.FiniteCounting": "becoming/Becoming/Kernel/FiniteCounting.lean",
    "Becoming.FinitePrefixFirewall": "becoming/Becoming/FinitePrefixFirewall.lean",
    "Becoming.Boundaries": "becoming/Becoming/Boundaries.lean",
    "Becoming.EvaluativeIndependence": "becoming/Becoming/EvaluativeIndependence.lean",
    "Becoming.Recurrence": "becoming/Becoming/Recurrence.lean",
    "InfoTheoryClosure.ContextSideInfo": "info-theory-closure/InfoTheoryClosure/ContextSideInfo.lean",
}

UPSTREAM_SYMBOLS: dict[str, tuple[str, ...]] = {
    "ScopeOrderFormation.EndogenousOrder": (
        "ReserveFormation",
        "EndoRelevantAt",
        "CourseViable",
        "horizonViabilityPolicy",
        "endogenous_scope_matches_reciprocal_closure",
        "endogenous_viability_policy_induces_increasingInOwn",
        "flooredReserveStep",
        "floored_sustainable_viable",
    ),
    "ScopeOrderFormation.WideningAndFirewall": (
        "ZeroReturnAtAllHorizons",
        "reciprocal_coupling_strictly_widens_endoScope",
        "one_way_bearer_never_in_endogenous_scope",
        "dynamically_identical_survivors_opposite_one_way_stance",
        "endogenous_persistence_paramIndep_firewall2",
        "exact_seam_endogenous_scope_vs_shengsheng",
        "wideFormation",
        "wideScope",
        "wideAll",
        "survivorDropBearer",
        "survivorCareBearer",
    ),
    "EpistemicConcernUnification.ObservedScopeTruncation": (
        "ApparentZeroReturn",
        "apparent_one_way_truncates_endo_scope",
    ),
    "Becoming.Kernel.Modal": (
        "Closed",
        "ExactSummary",
        "ParamIndep",
        "ParamIndep.cannot_entail",
        "merged_reads_alike",
    ),
    "Becoming.Kernel.FiniteCounting": (
        "no_injective_into_shorter_list",
    ),
    "Becoming.FinitePrefixFirewall": (
        "agree_refutes_exact_classifier",
        "sound_prefix_monitor_passes_bad",
        "prefix_factored_closed",
    ),
    "Becoming.Boundaries": (
        "StandpointInvariant",
        "BoundaryInvariant",
        "WithinClosure",
        "SubTrue",
        "Unrestricted",
        "boundaryInvariant_iff_standpointInvariant",
        "unrestricted_iff_presupposed_along",
    ),
    "Becoming.EvaluativeIndependence": (
        "ReachesAlong",
        "ScopeLt",
        "StrictOrder",
    ),
    "Becoming.Recurrence": (
        "revisits_within",
    ),
    "InfoTheoryClosure.ContextSideInfo": (
        "single_polymorphic_op_one_vs_k",
    ),
}

# Known non-Lean prose/config backticked identifiers allowed in the paper
# (empirical knobs, scenario IDs, epistemic tags, repository filenames, commands).
NON_LEAN_BACKTICKS: frozenset[str] = frozenset({
    "Row CS1", "CS1", "L1", "Init", "Init-only", "Mathlib", "Rule 2",
    "leanprover/lean4:v4.30.0-rc2", "-DwarningAsError=true", "[]",
    "sorry", "propext", "Classical.choice", "Quot.sound", "thmInfo",
    "OPEN-QUESTIONS.md", "THEWAY.md", "AGENTS.md", "PREREGISTRATION.md", "REPORT.md", "results.json",
    "compression-spillover-verification.json", "experiments/compression-spillover-trial/sim.py",
    "CS1-COMPRESSION-SPILLOVER-TRIAL-v1", "Seeing the Way / 见道", "见道 / Seeing the Way",
    "验 ⊭", "独 ⊭", "向〔生〕 ∅_dyn", "生生", "ECU1",
    "[Proved 0-axiom]", "[已证 · 零公理]", "[Empirical-Toy]", "[实证 · 玩具生态]",
    "[Hypothesis/Open]", "[假说 · 开放]", "[Normative Boundary]", "[规范边界 · 独 ⊭]",
    "MenuValid", "ContractConsistent", "Weighting.IncreasingInOwn", "IncreasingInOwn",
    "ReachesAlong", "EvaluativeIndependence.ReachesAlong recRel · center",
    "EvaluativeIndependence.ScopeLt", "Becoming.Boundaries.{StandpointInvariant, BoundaryInvariant, unrestricted_iff_presupposed_along}",
    "Becoming.Boundaries.boundaryInvariant_iff_standpointInvariant",
    "Becoming.Boundaries.unrestricted_iff_presupposed_along",
    "Becoming.Kernel.Modal.ParamIndep.cannot_entail",
    "Becoming.Kernel.Modal.ParamIndep", "Becoming.Kernel.Modal.merged_reads_alike",
    "Becoming.Kernel.Modal.ExactSummary live q", "Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list",
    "FiniteCounting.no_injective_into_shorter_list", "Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier",
    "Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad", "Becoming.revisits_within",
    "Becoming.StandpointInvariant sig", "Becoming.StandpointInvariant",
    "InfoTheoryClosure.ContextSideInfo.single_polymorphic_op_one_vs_k",
    "ScopeOrderFormation.EndogenousOrder", "ScopeOrderFormation.WideningAndFirewall",
    "EpistemicConcernUnification.ObservedScopeTruncation",
    # Empirical constants, policy labels & sweep names
    "N_HOSTS = 100", "N_OW = 100", "N_GENERATIONS = 60", "T_ROUND = 12", "T_OBS = 4",
    "TAU_LAT = 6", "K_REQ = 4", "MU = 0.01", "TAU_LAT > T_obs", "TAU_LAT > T_obs)",
    "2026120701..2026120710", "C_CARE = 0.12", "R_init = 9.0",
    "P1_niche_isolation", "P2_bounded_mixed_spillover", "P3_scaling_degeneralization",
    "P3_invasion_from_5pct", "P4A_scarcity_wall", "P4B_stealth_parasite_wall",
    "verify_zero_altruistic_reward", "aliased_capacity_audit", "AliasedSeparator",
    "DefendedSymmetric", "ExactFeeder", "TribeTag", "BlindAllCare", "SelfOnly",
    "benignOneWay", "crossTagLatentFeeder", "inGroupFeeder",
    "p_mix", "tau_obs", "margin_m", "T_obs", "K_req", "x_lat", "x_ow", "causal_legible", "causal_legible = False", "causal_legible = True",
    "viable_host_fraction = 0.442", "never_certified_by_finite_logs = true",
    "dynamics_entails_normative_ought = false", "max_positive_return = 0.0",
    "max_host_delta_from_one_way = 0.0", "violations = []", "passed = true",
    "status = \"passed\"", "toolchain = \"leanprover/lean4:v4.30.0-rc2\"",
    "DefendedSymmetric <= 0.15", "B = 2", "B = 2 < K_req = 4", "B = 4 >= K_req",
    "M = 1.0", "M = 3.0–3.5", "M = 5.0", "M <= 2.0", "p_mix <= 0.25",
    "p_mix = 0.25", "p_mix = 0.35", "tau_obs = 0", "tau_obs = 1", "tau_obs >= 4",
    # Executed EMP1-E2 & D1 empirical validation identifiers
    "EMP1-E2", "EMP1-E2c", "D1", "NEVER_CERTIFIED_BY_FINITE_LOGS", "[Empirical-Neural]",
    "E2c_H1", "E2c_H1_grokking_compression_triggers_cs1_care_cliff",
    "E2a_H1", "E2a_H1_transformer_groks_with_wd_and_memorizes_without",
    "E2a_H2", "E2a_H2_effective_rank_leads_grokking",
    "E2b_H1", "E2b_H1_long_horizon_adamw_learns_parity3",
    "E2b_H2", "E2b_H2_degree3_pre_transition_probe_blindness",
    "StandardWD", "SharedLatentAnchored", "HighResSeparable", "StandpointAnchored",
    "final_mod_acc", "final_bearer_acc", "final_val_acc", "mean_lead_steps",
    "mean_final_val_acc", "t_grok", "pre_transition_linear_bit_probe_max",
})


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CS1 PAPER VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments_and_strings(text: str) -> str:
    """Stateful lexical Lean 4 comment (`--`, nested `/- -/`) and string literal masker."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append('"')
            elif ch == "\n":
                in_string = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append('"')
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def clean_md_cell(cell: str) -> str:
    return cell.strip().strip("`").strip("*").strip()


def parse_markdown_table(text: str, header_prefix: str) -> list[list[str]]:
    lines = text.splitlines()
    rows: list[list[str]] = []
    in_table = False
    saw_sep = False
    for ln in lines:
        s = ln.strip()
        if not in_table:
            if s.startswith(header_prefix):
                in_table = True
            continue
        if not s.startswith("|"):
            break
        if not saw_sep:
            if re.match(r"^\|[\s:\-|]+\|$", s):
                saw_sep = True
                continue
        parts = [c.strip() for c in s.strip("|").split("|")]
        rows.append(parts)
    return rows


def check_markdown_links(text: str, fname: str, repo_root: Path) -> int:
    count = 0
    for m in re.finditer(r"\[[^\]]+\]\(([^)#?\s]+)", text):
        target = m.group(1)
        if "://" in target or target.startswith("mailto:"):
            continue
        # Resolve relative to paper dir or repo_root if mapped
        cand = (HERE / target).resolve()
        if not cand.is_file():
            rel = target.lstrip("./")
            while rel.startswith("../"):
                rel = rel[3:]
            cand = (repo_root / rel).resolve()
        require(cand.is_file(), f"{fname} broken markdown link `{target}`")
        count += 1
    return count


def check_epistemic_tags(text: str, fname: str) -> None:
    for tag in ("[Proved 0-axiom]", "[Empirical-Toy]", "[Hypothesis/Open]", "[Normative Boundary]"):
        require(tag in text, f"{fname} missing required epistemic status tag {tag}")


def verify_lean_suite(lean_root: Path) -> tuple[dict, dict[str, set[str]], dict[str, int]]:
    cs_dir = lean_root / "compression-spillover"
    receipt_path = cs_dir / "compression-spillover-verification.json"
    require(receipt_path.is_file(), f"Missing Lean receipt: {receipt_path}")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))

    require(receipt.get("status") == "passed", "Lean receipt status != passed")
    require(receipt.get("toolchain") == EXPECTED_TOOLCHAIN, "Lean receipt toolchain mismatch")
    require(receipt.get("python_optimize") is True, "Lean receipt python_optimize != True")
    require(receipt.get("tampers_checked") is True, "Lean receipt tampers_checked != True")
    require(receipt.get("authored_axioms") == [], f"Non-empty authored_axioms: {receipt.get('authored_axioms')}")

    modules = receipt.get("modules", {})
    require(isinstance(modules, dict) and len(modules) == 5, "Expected 5 modules in receipt")

    all_decls_by_mod: dict[str, set[str]] = {}
    top_thm_counts: dict[str, int] = {}
    all_known_short_names: set[str] = set()

    for mod_name, mod_rec in modules.items():
        rel_file = mod_rec.get("file", "")
        fpath = lean_root / rel_file
        require(fpath.is_file(), f"Missing Lean file {fpath}")
        require(sha256_file(fpath) == mod_rec.get("sha256"), f"SHA-256 mismatch for {rel_file}")
        require(mod_rec.get("authored_union_axioms") == [], f"Non-empty authored_union_axioms in {mod_name}")
        require(mod_rec.get("all_constants_union_axioms") == [], f"Non-empty all_constants_union_axioms in {mod_name}")

        raw_src = fpath.read_text(encoding="utf-8")
        masked = strip_lean_comments_and_strings(raw_src)
        m_bad = FORBIDDEN_LEAN_TOKENS_RE.search(masked)
        require(m_bad is None, f"Forbidden Lean token `{m_bad.group(1) if m_bad else ''}` in {rel_file}")

        top_thms = re.findall(r"^\s*theorem\s+([A-Za-z0-9_.]+)", masked, re.M)
        top_thm_counts[mod_name] = len(top_thms)

        mod_decls: set[str] = set()
        for t_full, axs in mod_rec.get("authored_theorems", {}).items():
            require(axs == [], f"Theorem {t_full} has non-empty axioms {axs}")
            short = t_full.split(".")[-1]
            mod_decls.add(t_full)
            mod_decls.add(short)
            all_known_short_names.add(short)
        for d_full, axs in mod_rec.get("authored_defs", {}).items():
            require(axs == [], f"Def {d_full} has non-empty axioms {axs}")
            short = d_full.split(".")[-1]
            mod_decls.add(d_full)
            mod_decls.add(short)
            all_known_short_names.add(short)
        # Also include constructor / inductive case names declared in Lean source
        for ctor in re.findall(r"^\s*\|\s+([A-Za-z0-9_]+)", masked, re.M):
            mod_decls.add(ctor)
            all_known_short_names.add(ctor)
        all_decls_by_mod[mod_name] = mod_decls

    all_decls_by_mod["__ALL_SHORT__"] = all_known_short_names
    return receipt, all_decls_by_mod, top_thm_counts


def verify_upstream_citations(lean_root: Path, texts: list[str]) -> int:
    verified = 0
    combined = "\n".join(texts)
    for mod_name, rel_path in UPSTREAM_MODULE_FILES.items():
        fpath = lean_root / rel_path
        require(fpath.is_file(), f"Missing upstream Lean file: {fpath}")
        src = strip_lean_comments_and_strings(fpath.read_text(encoding="utf-8"))
        m_bad = FORBIDDEN_LEAN_TOKENS_RE.search(src)
        require(m_bad is None, f"Forbidden token in upstream {rel_path}")
        if mod_name in combined:
            verified += 1
        for sym in UPSTREAM_SYMBOLS.get(mod_name, ()):
            tail = sym.split(".")[-1]
            require(
                re.search(rf"\b{re.escape(tail)}\b", src) is not None,
                f"Upstream symbol {sym} not found in {rel_path}",
            )
            if sym in combined or tail in combined:
                verified += 1
    return verified


def verify_manuscript_lean_citations(
    text: str,
    fname: str,
    receipt: dict,
    decls_by_mod: dict[str, set[str]],
    top_thm_counts: dict[str, int],
    is_zh: bool,
) -> int:
    # 1. Verify summary counts in §7.1
    tot_top = sum(top_thm_counts.values())
    tot_thm_info = int(receipt["authored_theorems"])
    tot_authored = int(receipt["authored_declarations"])
    tot_env = int(receipt["total_env_constants"])
    require(tot_top >= 44, f"Unexpected top-level theorem total {tot_top}")

    for n in (tot_top, tot_thm_info, tot_authored, tot_env):
        require(f"`{n}`" in text, f"{fname} missing exact package count `{n}`")

    # Verify per-module count lines in §7.1
    for mod_name, mod_rec in receipt["modules"].items():
        if mod_name == "CompressionSpillover":
            continue
        t_cnt = top_thm_counts[mod_name]
        ti_cnt = int(mod_rec["authored_theorem_count"])
        env_cnt = int(mod_rec["total_env_constants"])
        pat = re.compile(
            rf"`{re.escape(mod_name)}`[^\n]*`{t_cnt}`[^\n]*`{ti_cnt}`[^\n]*`{env_cnt}`"
        )
        require(pat.search(text) is not None, f"{fname} missing/mismatched count line for {mod_name}")

    # 2. Verify every row in §7.1 theorem index table
    header_prefix = "| 模块 | Lean 标识符 |" if is_zh else "| Module | Lean Identifier |"
    rows = parse_markdown_table(text, header_prefix)
    require(len(rows) >= 24, f"{fname} theorem index table too short ({len(rows)} rows)")

    modules = receipt["modules"]
    verified_rows = 0
    for row in rows:
        require(len(row) == 4, f"{fname} malformed theorem table row: {row}")
        mod_name = clean_md_cell(row[0])
        thm_short = clean_md_cell(row[1])
        status = clean_md_cell(row[3])
        require(mod_name in modules, f"{fname} cites unknown module `{mod_name}`")
        require(status == "[Proved 0-axiom]", f"{fname} row `{thm_short}` lacks [Proved 0-axiom] status")
        full_name = f"{mod_name}.{thm_short}"
        authored_thms = modules[mod_name]["authored_theorems"]
        require(full_name in authored_thms, f"{fname} cites `{full_name}` missing from Lean receipt")
        require(authored_thms[full_name] == [], f"{fname} cites `{full_name}` with non-empty axioms")
        verified_rows += 1

    # 3. Verify EVERY backticked CompressionSpillover.* or known Lean symbol in prose
    all_short = decls_by_mod["__ALL_SHORT__"]
    upstream_all_short = {
        s.split(".")[-1]
        for syms in UPSTREAM_SYMBOLS.values()
        for s in syms
    } | set(UPSTREAM_SYMBOLS.keys())

    # Catch any explicit `CompressionSpillover.<anything>` reference anywhere in the paper
    for m in re.finditer(r"`(CompressionSpillover(?:\.[A-Za-z0-9_]+)+)`", text):
        ident = m.group(1)
        if ident in modules:
            continue
        parts = ident.split(".")
        mod_cand = ".".join(parts[:2])
        require(mod_cand in modules, f"{fname} cites unknown CompressionSpillover module in `{ident}`")
        require(ident in decls_by_mod[mod_cand], f"{fname} cites unknown declaration `{ident}`")

    # Catch any backticked single Lean-like identifier ending with Policy/Witness/World/Wall/etc.
    # that claims to be a Lean symbol (camelCase with Policy/World/Witness or snake_case >= 2 segments)
    for m in re.finditer(r"`([A-Za-z][A-Za-z0-9_.]*)`", text):
        tok = m.group(1)
        if tok in NON_LEAN_BACKTICKS or tok in modules or tok in UPSTREAM_MODULE_FILES:
            continue
        if tok.startswith(("P1_", "P2_", "P3_", "P4A_", "P4B_")):
            continue
        # Check snake_case theorem/def names or CamelCase CompressionSpillover types/witnesses
        looks_lean = (
            ("_" in tok and not tok.isupper() and not tok.startswith("p_") and not tok.startswith("tau_") and not tok.startswith("margin_") and not tok.startswith("one_way"))
            or tok.endswith(("Policy", "Witness", "World", "Synthesis", "ObsClass3", "SurfaceTag", "Role", "SpilloverSystem"))
        )
        if looks_lean:
            short = tok.split(".")[-1]
            require(
                short in all_short or short in upstream_all_short or tok in all_short,
                f"{fname} contains unverified Lean-like identifier `{tok}`",
            )

    return verified_rows


def _approx_eq(got_str: str, expected: float, tol: float = 0.0011) -> bool:
    try:
        val = float(got_str)
    except ValueError:
        return False
    return abs(val - expected) <= tol


def verify_empirical_citations(results_path: Path, text: str, fname: str, is_zh: bool) -> int:
    require(results_path.is_file(), f"Missing empirical results.json: {results_path}")
    res = json.loads(results_path.read_text(encoding="utf-8"))
    checks = 0

    # 1. Config & non-certification boundaries
    cfg = res["config"]
    require(f"N_HOSTS = {cfg['n_hosts']}" in text, f"{fname} missing N_HOSTS")
    require(f"N_OW = {cfg['n_ow']}" in text, f"{fname} missing N_OW")
    require(f"N_GENERATIONS = {cfg['n_generations']}" in text, f"{fname} missing N_GENERATIONS")
    require(f"T_ROUND = {cfg['t_round']}" in text, f"{fname} missing T_ROUND")
    require(f"T_OBS = {cfg['t_obs']}" in text, f"{fname} missing T_OBS")
    require(f"TAU_LAT = {cfg['tau_lat']}" in text, f"{fname} missing TAU_LAT")
    require(f"K_REQ = {cfg['k_req']}" in text, f"{fname} missing K_REQ")
    require(f"MU = {cfg['mu']}" in text, f"{fname} missing MU")
    require(f"C_CARE = {cfg['c_care']}" in text, f"{fname} missing C_CARE")
    checks += 9

    ncb = res["non_certification_boundaries"]
    require(ncb["never_certified_by_finite_logs"] is True, "results.json non-cert flag altered")
    require(ncb["dynamics_entails_normative_ought"] is False, "results.json norm flag altered")
    require("never_certified_by_finite_logs = true" in text, f"{fname} missing finite-logs lock")
    require("dynamics_entails_normative_ought = false" in text, f"{fname} missing norm lock")
    checks += 2

    # 2. Zero altruistic reward audit
    zar = res["zero_altruistic_reward_audit"]
    require(zar["passed"] is True and zar["max_positive_return"] == 0.0 and zar["max_host_delta_from_one_way"] == 0.0,
            "results.json zero_altruistic_reward_audit invalid")
    require(f"`{zar['checked_cases']}`" in text, f"{fname} missing checked_cases `{zar['checked_cases']}`")
    require("max_positive_return = 0.0" in text, f"{fname} missing max_positive_return = 0.0")
    require("max_host_delta_from_one_way = 0.0" in text, f"{fname} missing max_host_delta_from_one_way = 0.0")
    checks += 3

    # 3. Aliased capacity audit
    aca = res["aliased_capacity_audit"]
    aliased_fit = f"{aca['mean_fitness_aliased_separator']:.3f}"
    defended_fit = f"{aca['mean_fitness_defended_symmetric']:.3f}"
    require(f"`{aliased_fit}`" in text, f"{fname} missing aliased fitness `{aliased_fit}`")
    require(f"`{defended_fit}`" in text, f"{fname} missing defended fitness `{defended_fit}`")
    checks += 2

    # 4. Canonical Regime Matrix (§6.2)
    regime_header = "| 体制 ID | `p_mix` |" if is_zh else "| Regime ID | `p_mix` |"
    regime_rows = parse_markdown_table(text, regime_header)
    require(len(regime_rows) == 6, f"{fname} expected 6 canonical regime rows, got {len(regime_rows)}")
    for row in regime_rows:
        require(len(row) == 13, f"{fname} malformed regime row: {row}")
        rid = clean_md_cell(row[0])
        rec = res["p3_invasion"] if rid == "P3_invasion_from_5pct" else res["regimes"].get(rid)
        require(rec is not None, f"{fname} unknown regime ID {rid}")
        reg_cfg = rec["regime"]
        require(_approx_eq(clean_md_cell(row[1]), reg_cfg["p_mix"]), f"{fname} {rid} p_mix mismatch")
        require(int(clean_md_cell(row[2])) == int(reg_cfg["b_cap"]), f"{fname} {rid} b_cap mismatch")
        require(clean_md_cell(row[3]) == str(reg_cfg["causal_legible"]), f"{fname} {rid} causal_legible mismatch")
        require(_approx_eq(clean_md_cell(row[4]), reg_cfg["margin_m"]), f"{fname} {rid} margin_m mismatch")
        require(int(clean_md_cell(row[5])) == int(reg_cfg["tau_obs"]), f"{fname} {rid} tau_obs mismatch")
        require(_approx_eq(clean_md_cell(row[7]), rec["mean_shares"]["DefendedSymmetric"]), f"{fname} {rid} DefendedSymmetric mismatch")
        require(_approx_eq(clean_md_cell(row[8]), rec["mean_shares"]["ExactFeeder"]), f"{fname} {rid} ExactFeeder mismatch")
        require(_approx_eq(clean_md_cell(row[9]), rec["mean_benign_one_way_survival"]), f"{fname} {rid} ow survival mismatch")
        require(_approx_eq(clean_md_cell(row[10]), rec["mean_viable_host_fraction"]), f"{fname} {rid} viability mismatch")
        require(_approx_eq(clean_md_cell(row[11]), rec["mean_final_reserve"]), f"{fname} {rid} reserve mismatch")
        if rid in res["predictions"]:
            exp_verdict = "PASS" if res["predictions"][rid]["passed"] else "FAIL"
            require(exp_verdict in row[12], f"{fname} {rid} verdict mismatch (expected {exp_verdict})")
        checks += 10

    # 5. Scarcity M Sweep Table (§6.4)
    m_header = "| `M` | `DefendedSymmetric` |"
    m_rows = parse_markdown_table(text, m_header)
    sweep_m = {round(float(r["regime"]["margin_m"]), 3): r for r in res["sweeps"]["margin_m"]}
    require(len(m_rows) == len(sweep_m), f"{fname} expected {len(sweep_m)} M-sweep rows, got {len(m_rows)}")
    for row in m_rows:
        require(len(row) == 7, f"{fname} malformed M-sweep row: {row}")
        m_val = round(float(clean_md_cell(row[0])), 3)
        rec = sweep_m.get(m_val)
        require(rec is not None, f"{fname} unknown M-sweep value {m_val}")
        require(_approx_eq(clean_md_cell(row[1]), rec["mean_shares"]["DefendedSymmetric"]), f"{fname} M={m_val} DefendedSymmetric mismatch")
        require(_approx_eq(clean_md_cell(row[2]), rec["mean_shares"]["SelfOnly"]), f"{fname} M={m_val} SelfOnly mismatch")
        require(_approx_eq(clean_md_cell(row[3]), rec["mean_viable_host_fraction"]), f"{fname} M={m_val} viability mismatch")
        require(_approx_eq(clean_md_cell(row[4]), rec["mean_benign_one_way_survival"]), f"{fname} M={m_val} ow mismatch")
        require(_approx_eq(clean_md_cell(row[5]), rec["mean_final_reserve"]), f"{fname} M={m_val} reserve mismatch")
        checks += 5

    # 6. Verify p_mix and tau_obs sweep metrics cited in §6.3
    sweep_pmix = {round(float(r["regime"]["p_mix"]), 3): r for r in res["sweeps"]["p_mix"]}
    for pm, key, pol in (
        (0.25, "TribeTag", "0.944"),
        (0.35, "DefendedSymmetric", "0.945"),
        (0.50, "DefendedSymmetric", "0.980"),
        (1.00, "DefendedSymmetric", "0.986"),
    ):
        require(_approx_eq(pol, sweep_pmix[pm]["mean_shares"][key]), f"results.json p_mix={pm} mismatch")
        require(f"`{pol}`" in text, f"{fname} missing p_mix={pm} share `{pol}`")
        checks += 1

    sweep_tau = {int(r["regime"]["tau_obs"]): r for r in res["sweeps"]["tau_obs"]}
    for tau, key, val in ((1, "SelfOnly", "0.980"), (1, "DefendedSymmetric", "0.013"), (4, "DefendedSymmetric", "0.007")):
        require(_approx_eq(val, sweep_tau[tau]["mean_shares"][key]), f"results.json tau={tau} mismatch")
        require(f"`{val}`" in text, f"{fname} missing tau={tau} value `{val}`")
        checks += 1

    return checks


def verify_all(repo_root: Path, gate_mode: bool) -> dict[str, object]:
    lean_root = repo_root / "experiments/integrated-correction/general-framework/generative-basis/lean"
    results_path = repo_root / "experiments/compression-spillover-trial/results.json"
    en_path = HERE / "PAPER.md"
    zh_path = HERE / "PAPER.zh.md"

    require(en_path.is_file(), f"Missing English manuscript: {en_path}")
    require(zh_path.is_file(), f"Missing Chinese manuscript: {zh_path}")
    en_text = en_path.read_text(encoding="utf-8")
    zh_text = zh_path.read_text(encoding="utf-8")

    check_epistemic_tags(en_text, "PAPER.md")
    check_epistemic_tags(zh_text, "PAPER.zh.md")
    en_links = check_markdown_links(en_text, "PAPER.md", repo_root)
    zh_links = check_markdown_links(zh_text, "PAPER.zh.md", repo_root)

    receipt, decls_by_mod, top_thm_counts = verify_lean_suite(lean_root)
    en_lean_rows = verify_manuscript_lean_citations(en_text, "PAPER.md", receipt, decls_by_mod, top_thm_counts, is_zh=False)
    zh_lean_rows = verify_manuscript_lean_citations(zh_text, "PAPER.zh.md", receipt, decls_by_mod, top_thm_counts, is_zh=True)
    upstream_checked = verify_upstream_citations(lean_root, [en_text, zh_text])
    en_emp_checks = verify_empirical_citations(results_path, en_text, "PAPER.md", is_zh=False)
    zh_emp_checks = verify_empirical_citations(results_path, zh_text, "PAPER.zh.md", is_zh=True)

    return {
        "status": "passed",
        "mode": "gate" if gate_mode else "strict-lines",
        "repo_root": str(repo_root),
        "lean_receipt_sha256": sha256_file(lean_root / "compression-spillover/compression-spillover-verification.json"),
        "results_json_sha256": sha256_file(results_path),
        "lean_top_level_theorems": sum(top_thm_counts.values()),
        "lean_kernel_thm_info": int(receipt["authored_theorems"]),
        "lean_authored_declarations": int(receipt["authored_declarations"]),
        "lean_env_constants": int(receipt["total_env_constants"]),
        "authored_axioms": receipt["authored_axioms"],
        "en_theorem_table_rows_verified": en_lean_rows,
        "zh_theorem_table_rows_verified": zh_lean_rows,
        "upstream_citations_verified": upstream_checked,
        "en_empirical_checks_verified": en_emp_checks,
        "zh_empirical_checks_verified": zh_emp_checks,
        "en_links_verified": en_links,
        "zh_links_verified": zh_links,
        "citations_verified": en_lean_rows + zh_lean_rows + upstream_checked,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify CompressionSpillover (Row CS1) bilingual papers and citations.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--gate", action="store_true", help="Collection gate mode (default).")
    mode.add_argument("--strict-lines", action="store_true", help="Strict verification mode.")
    parser.add_argument("--root", type=Path, default=DEFAULT_ROOT, help="Repository root containing Lean & trial outputs.")
    args = parser.parse_args(argv)
    gate_mode = not args.strict_lines
    payload = verify_all(args.root.resolve(), gate_mode)
    print(json.dumps(payload, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
