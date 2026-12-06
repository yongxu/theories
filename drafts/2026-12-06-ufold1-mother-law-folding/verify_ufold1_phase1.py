#!/usr/bin/env python3
"""Verify UFOLD1 Phase 1 Tier-1 7-caller rewire and Rank-4/Rank-6 fold (`EXACT_LEAN=0`).

Pure Python 3 stdlib (`-O`-safe, zero bare `assert`, zero `lean`/`lake` invocations).
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

LEAN_REL = Path("experiments/integrated-correction/general-framework/generative-basis/lean")
KIT_REL = Path("experiments/external-review-kit")
DRAFT_REL = Path("drafts/2026-12-06-ufold1-mother-law-folding")

EXPECTED_REWIRED: dict[str, tuple[str, ...]] = {
    "ObservationalChannels.ObservationalFidelity": (
        "crypto-closure/CryptoClosure/ComputationalIndistinguishability.lean",
        "crypto-closure/CryptoClosure/ThresholdAndAPSBridge.lean",
        "polytime-oversight/PolyTimeOversight/AsymptoticIndistinguishability.lean",
        "polytime-oversight/PolyTimeOversight/OversightBlindnessAndDelegation.lean",
        "probability-closure/ProbabilityClosure/CausalSCM.lean",
        "probability-closure/ProbabilityClosure/DriftCoupling.lean",
        "probability-closure/ProbabilityClosure/SequentialDetection.lean",
        "quantitative-transfer/QuantitativeTransfer.lean",
    ),
    "ProbabilityCore.FiniteProbKrylov": (
        "daoli-l2/DaoliL2HostBridge.lean",
        "endogenous-discovery/EndogenousDiscovery/DistributionalWall.lean",
        "survival-distinguishability/SurvivalDistinguishability.lean",
    ),
}
PRESERVED_THMS_CONSEQ = (
    "FinDist.ext",
    "pushforward_comp",
    "tvDist_nonneg",
    "tvDist_self",
    "tvDist_symm",
    "tvDist_triangle",
    "tvDist_pushforward_le",
    "massOutside_nonneg",
    "optimal_query_tv_floor",
    "empty_source_infeasible",
    "diagSupport_fst_eq_snd",
)
PRESERVED_THMS_BRIDGES = (
    "krylovSub_mono",
    "stepLinearMap_mem_krylovSub_succ",
    "krylovSub_step_eq_of_eq",
    "krylovSub_stabilizes_from",
    "krylovSub_stabilizes_before_card",
    "wordVec_mem_krylovSub_pred",
)
FOLDED_CD_SYMS = (
    "diagSupport",
    "fourFifthsBool",
    "oneFifthBool",
    "diagLift",
    "uniformPairBool",
    "fairBool",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def find_repo_root() -> Path:
    here = Path(__file__).resolve()
    for p in here.parents:
        if (p / LEAN_REL / "periphery-manifest.json").is_file():
            return p
    raise RuntimeError("Could not locate repository root")


def strip_lean_comments(text: str) -> str:
    """Strip /- ... -/ block comments and -- line comments while keeping newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def main() -> int:
    root = find_repo_root()
    lean_root = root / LEAN_REL

    legacy_pat = re.compile(r"^\s*import\s+(ObservationalFidelity|FiniteProbKrylov)(?:\s|$)", re.M)
    remaining: list[str] = []
    for lean_file in sorted(lean_root.rglob("*.lean")):
        if ".lake" in lean_file.parts:
            continue
        cleaned = strip_lean_comments(lean_file.read_text(encoding="utf-8"))
        if legacy_pat.search(cleaned):
            remaining.append(lean_file.relative_to(lean_root).as_posix())
    require(remaining == [], f"Remaining un-rewired shell imports: {remaining}")

    verified_packages: set[str] = set()
    verified_files = 0
    for canonical_imp, rels in EXPECTED_REWIRED.items():
        imp_pat = re.compile(rf"^\s*import\s+{re.escape(canonical_imp)}(?:\s|$)", re.M)
        for rel in rels:
            fp = lean_root / rel
            require(fp.is_file(), f"Missing rewired file: {rel}")
            cleaned = strip_lean_comments(fp.read_text(encoding="utf-8"))
            require(bool(imp_pat.search(cleaned)), f"Missing {canonical_imp} import in {rel}")
            verified_packages.add(rel.split("/", 1)[0])
            verified_files += 1

    ed_checker = (lean_root / "endogenous-discovery/check_endogenous_discovery.py").read_text(encoding="utf-8")
    require('"ProbabilityCore.FiniteProbKrylov"' in ed_checker, "Missing canonical import in check_endogenous_discovery.py")
    require('"FiniteProbKrylov"' not in ed_checker, "Stale FiniteProbKrylov string in L2 allowlist")

    folded_count = 0
    dl_cleaned = strip_lean_comments((lean_root / "consequence-duality/DualityLifting.lean").read_text(encoding="utf-8"))
    require(
        re.search(r"^\s*noncomputable\s+abbrev\s+pushKernel\b", dl_cleaned, re.M) is not None,
        "DualityLifting.pushKernel must be abbrev",
    )
    require("FiniteProb.pushKernel P.row" in dl_cleaned, "DualityLifting.pushKernel must delegate to FiniteProb.pushKernel")
    require(
        re.search(r"\bdef\s+pushKernel\b", dl_cleaned) is None,
        "Duplicate def pushKernel still present in DualityLifting.lean",
    )
    folded_count += 1

    cd_cleaned = strip_lean_comments((lean_root / "consequence-duality/ConsequenceDuality.lean").read_text(encoding="utf-8"))
    require(
        re.search(r"^\s*import\s+ObservationalChannels\.ObservationalFidelity(?:\s|$)", cd_cleaned, re.M) is not None,
        "ConsequenceDuality.lean must import ObservationalChannels.ObservationalFidelity",
    )
    for sym in FOLDED_CD_SYMS:
        require(
            re.search(rf"\babbrev\s+{re.escape(sym)}\b", cd_cleaned) is not None,
            f"ConsequenceDuality.{sym} must be abbrev",
        )
        require(f"ObservationalFidelity.{sym}" in cd_cleaned, f"ConsequenceDuality.{sym} must forward to ObservationalFidelity")
        require(
            re.search(rf"\bdef\s+{re.escape(sym)}\b", cd_cleaned) is None,
            f"Duplicate def {sym} still present in ConsequenceDuality.lean",
        )
        folded_count += 1

    preserved_count = 0
    for thm in PRESERVED_THMS_CONSEQ:
        require(re.search(rf"^\s*theorem\s+{re.escape(thm)}\b", cd_cleaned, re.M) is not None, f"Missing {thm} in ConsequenceDuality")
        preserved_count += 1

    db_cleaned = strip_lean_comments((lean_root / "consequence-duality/DualityBridges.lean").read_text(encoding="utf-8"))
    for thm in PRESERVED_THMS_BRIDGES:
        require(re.search(rf"^\s*theorem\s+{re.escape(thm)}\b", db_cleaned, re.M) is not None, f"Missing {thm} in DualityBridges")
        preserved_count += 1

    for shell in ("observational-fidelity/ObservationalFidelity.lean", "finite-prob-krylov/FiniteProbKrylov.lean"):
        require((lean_root / shell).is_file(), f"Compat shell must stay intact until M5: {shell}")

    kit_dir = root / KIT_REL
    if str(kit_dir) not in sys.path:
        sys.path.insert(0, str(kit_dir))
    import tier1_rewire_plan as trp  # noqa: E402

    trp_plan = trp.build_plan(root, run_simulation=False)
    require(
        trp_plan["status"] == "fulfilled_zero_remaining_callers",
        f"Unexpected tier1_rewire_plan status: {trp_plan.get('status')}",
    )
    require(
        trp_plan["summary"]["remaining_import_lines"] == 0,
        f"Expected 0 remaining import lines in tier1_rewire_plan: {trp_plan['summary']}",
    )

    forbidden_prefix = "/" + "Users/"
    paths_to_scan = [
        lean_root / rel
        for rel in [r for rs in EXPECTED_REWIRED.values() for r in rs]
        + [
            "endogenous-discovery/check_endogenous_discovery.py",
            "consequence-duality/DualityLifting.lean",
            "consequence-duality/ConsequenceDuality.lean",
        ]
    ]
    paths_to_scan.extend(sorted((root / DRAFT_REL).rglob("*")))
    paths_to_scan.extend(sorted(kit_dir.rglob("*")))
    for fp in paths_to_scan:
        if fp.is_file():
            require(
                forbidden_prefix not in fp.read_text(encoding="utf-8", errors="ignore"),
                f"Home path leak in {fp.relative_to(root).as_posix()}",
            )

    out = {
        "status": "passed",
        "mode": "EXACT_LEAN=0",
        "remaining_legacy_shell_imports": len(remaining),
        "rewired_files": verified_files,
        "rewired_packages": len(verified_packages),
        "folded_defs": folded_count,
        "preserved_forwarding_theorems": preserved_count,
        "tier1_rewire_plan_status": trp_plan["status"],
    }
    print(json.dumps(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
