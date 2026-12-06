#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `FiniteSampleNonlinearDiscovery` (`Row FSD1`: 1 L1 `0`-ax + 2 L2 Mathlib + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment, string, & char-literal stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, `'...'`).
2. Forbidden-token & multi-line import scanner (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
   `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`,
   `#eval`, `#reduce`, `#exit`, `set_option warningAsError/linter.*`, `have/let _ :=`, `run_cmd`/`elab`/`macro`,
   or forbidden `UniversalKernel`/`QuantumOperatorLayer`/`Mathlib` in L1), plus `MARKET_WORDS`, Gate 3c
   (`*firewall*` identifiers), Gate 2 unused `_h...` theorem premises, and home-directory path-leak checks.
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   0 errors, 0 warnings) using single-threaded env by default (`LEAN_NUM_THREADS=1`, `BECOMING_LEAN_SLOTS=1`).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`, **transitive**
   `env.header.moduleData` DFS traversal, `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`, `isUnsafe`,
   `lambdaTelescope` unused-Prop-premise check on authored theorems, and non-source-ranged compiler-helper checks.
5. Supports `--static-only` (`EXACT_LEAN=0`), `--l1-only` (Phase 1 L1 `[]` compile ONLY, never touches L2 Mathlib),
   `--with-tampers`, and `--check-only` without overwriting `utc`.

Limitations & Failure Walls: static scans and kernel-axiom checks verify formal syntactic/kernel
compliance only and never establish empirical model correspondence (Rule 2), eternal safety from
finite passing prefixes (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), or normative choices (`独 ⊭`).
"""
from __future__ import annotations

import argparse
import contextlib
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PACKAGE = "FiniteSampleNonlinearDiscovery"
RECEIPT_FILE = HERE / "finite-sample-nonlinear-discovery-verification.json"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\s*\[[^\]]*\bimplemented_by\b",
    r"@\s*\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"\bset_option\s+(?:warningAsError|linter\.)",
    r"\b(?:have|let)\s+_\s*:=",
    r"#\s*(?:eval|reduce|exit)\b",
    r"\b(?:run_cmd|elab|macro|initialize)\b",
)
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")
PHASE_FORBIDDEN_IMPORTS = ("UniversalKernel", "QuantumOperatorLayer")
PATH_LEAK = "/" + "Users" + "/"

MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing",
    "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted",
    "pay", "pays", "paying", "payment", "payments", "paid",
    "price", "prices", "priced", "pricing",
    "spend", "spends", "spending", "spent",
    "accounting",
    "credit", "credits", "credited", "crediting",
    "fee", "fees",
    "profit", "profits", "profitable",
    "fund", "funds", "funded", "funding",
})

CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification for `Row FSD1` (`FiniteSampleNonlinearDiscovery`) "
    "across one zero-axiom Init-only L1 module (`SampleRankDriftCone`), two standard-Mathlib L2 "
    "modules (`FiniteSampleSpectralGap`, `ExponentialDegreeAndDriftWall`), and unified root barrel "
    "(`FiniteSampleNonlinearDiscovery`). Closes the `CCE1` (population-only continuous emergence) × "
    "`ECU1` (fixed-subspace epistemic concern) × `08-METHOD` Item 7 (finite-sample nonlinear discovery "
    "under moving targets) gap by coupling discrete four-way phase cones (`N, (r, d), k, probeDraw`), "
    "quantitative symmetric Rayleigh spectral-gap survival and Chebyshev `N_crit(gap, δ)` floors, "
    "degree-`d` Walsh hypercube `2^d` `L²` / `2^(d-1)` undersampling & Le Cam/Pinsker `Ω(2^(d-1))` "
    "sample lower bounds, moving-target SGD tracking vs `v * k > gapMargin` drift outrun, and "
    "reserve cadence squeeze inside `FiniteSampleDiscoveryMasterWitness` with explicit `验 ⊭` "
    "(`DiscoveryModelWorldWall`) and `独 ⊭` (`DiscoveryEvaluativeBoundary`) walls. "
    "Limitations and failure walls: theorems hold only inside explicit discrete phase-cone, "
    "finite-dimensional Euclidean, Walsh-hypercube, and star-cocoercive moving-target models "
    "(Rule 2 empirical correspondence boundary — not proved for deployed neural nets or unbounded "
    "continuous spaces); finite passing traces never certify eternal safety "
    "(`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`); formal countermodels exhibit failure under sample "
    "starvation, degree explosion, sub-rank backfire, drift-speed overflow, and reserve squeeze; "
    "and mechanistic invariants never entail normative selections (`独 ⊭`)."
)

COMPILER_SUFFIXES = (
    ".mk.injEq",
    ".injEq",
    ".inj",
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".sizeOf_spec",
    ".below",
    ".brecOn",
    ".binductionOn",
    ".eq_1",
    ".eq_2",
    ".eq_3",
    ".eq_4",
    ".eq_5",
    ".eq_6",
    ".eq_7",
    ".eq_8",
    ".eq_def",
)
INTERNAL_SPLITTER_MARKERS = ("._match_", ".match_", "._proof_", "._simp_", ".eq_def", ".eq_")

MODULE_SPECS = [
    {
        "mod": "FiniteSampleNonlinearDiscovery.SampleRankDriftCone",
        "rel": "finite-sample-nonlinear-discovery/FiniteSampleNonlinearDiscovery/SampleRankDriftCone.lean",
        "layer": "L1",
        "expected": frozenset({
            "FiniteSampleNonlinearDiscovery.add_sub_le_of_le",
            "FiniteSampleNonlinearDiscovery.sub_pos_of_lt",
            "FiniteSampleNonlinearDiscovery.le_add_sub_of_le",
            "FiniteSampleNonlinearDiscovery.add_sub_eq_add_sub_of_le",
            "FiniteSampleNonlinearDiscovery.add_sub_eq_sub_sub_of_lt",
            "FiniteSampleNonlinearDiscovery.discoveryOrbit_succ",
            "FiniteSampleNonlinearDiscovery.nextResidual_in_rank_window",
            "FiniteSampleNonlinearDiscovery.nextResidual_subrank",
            "FiniteSampleNonlinearDiscovery.nextResidual_subthreshold_sample",
            "FiniteSampleNonlinearDiscovery.probe_cadence_outrun_by_drift_wall",
            "FiniteSampleNonlinearDiscovery.outflow_exceeds_inflow_wall",
            "FiniteSampleNonlinearDiscovery.adaptive_rank_undershoot_backfire",
            "FiniteSampleNonlinearDiscovery.rank_overshoot_drain_wall",
            "FiniteSampleNonlinearDiscovery.subthreshold_sample_noise_wall",
            "FiniteSampleNonlinearDiscovery.stepState_preserves_viableGuard",
            "FiniteSampleNonlinearDiscovery.feasible_discovery_cone_preserves_viability",
            "FiniteSampleNonlinearDiscovery.feasibleConeRun_viable",
            "FiniteSampleNonlinearDiscovery.coneResidualDissipative_gfp_viability",
            "FiniteSampleNonlinearDiscovery.driftOutrunCountermodel",
            "FiniteSampleNonlinearDiscovery.subRankBackfireCountermodel",
            "FiniteSampleNonlinearDiscovery.rankOvershootCountermodel",
            "FiniteSampleNonlinearDiscovery.feasibleDiscoveryConeWitness",
        }),
    },
    {
        "mod": "FiniteSampleNonlinearDiscovery.FiniteSampleSpectralGap",
        "rel": "finite-sample-nonlinear-discovery/FiniteSampleNonlinearDiscovery/FiniteSampleSpectralGap.lean",
        "layer": "L2",
        "expected": frozenset({
            "FiniteSampleNonlinearDiscovery.matVec_add_vec",
            "FiniteSampleNonlinearDiscovery.matVec_smul_vec",
            "FiniteSampleNonlinearDiscovery.quadForm_symm",
            "FiniteSampleNonlinearDiscovery.quadForm_add_left",
            "FiniteSampleNonlinearDiscovery.quadForm_add_right",
            "FiniteSampleNonlinearDiscovery.quadForm_smul_left",
            "FiniteSampleNonlinearDiscovery.quadForm_smul_right",
            "FiniteSampleNonlinearDiscovery.quadForm_matAdd",
            "FiniteSampleNonlinearDiscovery.rayleighForm_add_vec",
            "FiniteSampleNonlinearDiscovery.abs_quadForm_le_frobNorm",
            "FiniteSampleNonlinearDiscovery.abs_rayleighForm_le_frobNorm_mul_sq",
            "FiniteSampleNonlinearDiscovery.rayleighForm_perturb_abs_le",
            "FiniteSampleNonlinearDiscovery.rayleigh_gap_survives_of_two_mul_perturb_lt",
            "FiniteSampleNonlinearDiscovery.subspace_alignment_preserved",
            "FiniteSampleNonlinearDiscovery.top_eigenvector_alignment_preserved",
            "FiniteSampleNonlinearDiscovery.probOf_nonneg",
            "FiniteSampleNonlinearDiscovery.probOf_le_one",
            "FiniteSampleNonlinearDiscovery.probOf_mono",
            "FiniteSampleNonlinearDiscovery.markov_finDist",
            "FiniteSampleNonlinearDiscovery.avg_uncorrelated_frobSqNorm_decay",
            "FiniteSampleNonlinearDiscovery.finite_sample_chebyshev_nCrit",
            "FiniteSampleNonlinearDiscovery.cone_and_nCrit_joint_certificate",
            "FiniteSampleNonlinearDiscovery.subthreshold_sample_noise_inverts_top_eigendirection",
        }),
    },
    {
        "mod": "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall",
        "rel": "finite-sample-nonlinear-discovery/FiniteSampleNonlinearDiscovery/ExponentialDegreeAndDriftWall.lean",
        "layer": "L2",
        "expected": frozenset({
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.sgn_not",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.sgn_sq",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.chi_sq",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.chi_values",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.toggle_involutive",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.toggle_ne_self",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.chi_toggle_mem",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.uniformSum_chi_eq_zero_of_nonempty",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.chi_univ_mul_chi",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.uniformSum_chi_univ_mul_chi_eq_zero",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.parity_orthogonal_to_all_strict_submonomials",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.sum_one_hypercube",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.low_degree_approximation_l2_floor_on_parity",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.missing_pair_of_card_lt_half",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.undersampled_parity_consistent_sign_flip",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.neg_log_one_sub_ge_two_sq",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.binary_pinsker_ineq",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.finite_pinsker_ineq",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.two_mul_tvDist_le_sqrt_two_kl",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.iid_absCont",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.iid_klDiv_eq_mul",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.lecam_two_point_tv_floor",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.lecam_two_point_pinsker_bound",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.lecam_two_point_sample_lower_bound",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.wald_chernoff_pinsker_sample_floor",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.sum_two_point_support",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.hypercube_pair_tvDist",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.hypercube_pair_klDiv",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.hypercube_pair_absCont",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.degree_d_hypercube_lecam_sample_floor",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.driftTarget_step_norm",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.driftTarget_cadence_norm",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.drift_velocity_cadence_outruns_gap_margin",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.feasible_tracking_corridor_half_margin",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.feasible_general_rate_tracking_corridor",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.cycleReserve_sustainable",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.cycleReserve_drains_below_floor",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.probe_draw_vs_drift_squeeze_boundary",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.feasible_four_way_cone_witness",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.sample_starvation_wall_witness",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.degree_explosion_wall_witness",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.drift_speed_overflow_wall_witness",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.reserve_squeeze_wall_witness",
            "FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall.four_way_sample_degree_drift_reserve_wall",
        }),
    },
    {
        "mod": "FiniteSampleNonlinearDiscovery",
        "rel": "finite-sample-nonlinear-discovery/FiniteSampleNonlinearDiscovery.lean",
        "layer": "L2",
        "expected": frozenset({
            "FiniteSampleNonlinearDiscovery.finite_sample_discovery_model_world_wall",
            "FiniteSampleNonlinearDiscovery.finiteSampleDiscoveryLaw_inhabited",
            "FiniteSampleNonlinearDiscovery.finite_sample_discovery_evaluative_boundary",
            "FiniteSampleNonlinearDiscovery.finite_sample_discovery_master_synthesis",
        }),
    },
]

EXPECTED: dict[str, frozenset[str]] = {spec["mod"]: spec["expected"] for spec in MODULE_SPECS}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def name_words(full: str) -> list[str]:
    return [
        w.lower()
        for part in re.split(r"[._']", full)
        for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+", part)
    ]


def check_decl_name_hygiene(name: str, context: str) -> None:
    require("firewall" not in name.lower(), f"Forbidden Gate 3c 'firewall' in identifier {name!r} ({context})")
    bad_mkt = sorted(set(name_words(name)) & MARKET_WORDS)
    require(not bad_mkt, f"Forbidden MARKET_WORDS {bad_mkt} in identifier {name!r} ({context})")


def strip_comments_lexical(src: str) -> str:
    """State-machine comment, string, & char-literal stripper preserving newlines."""
    out = list(src)
    index = depth = 0
    string = line = False
    n = len(src)
    while index < n:
        ch = src[index]
        pair = src[index : index + 2]
        width = 1
        if line:
            line = ch != "\n"
        elif depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                width = 2
        elif string:
            if ch == "\\":
                width = min(2, n - index)
            elif ch == '"':
                string = False
        elif pair == "--":
            line = True
            width = 2
        elif pair == "/-":
            depth = 1
            width = 2
        elif ch == '"':
            string = True
        elif ch == "'" and (literal := CHAR_LITERAL.match(src, index)):
            width = literal.end() - index
        else:
            index += 1
            continue
        for pos in range(index, index + width):
            if out[pos] != "\n":
                out[pos] = " "
        index += width
    require(depth == 0, "Unclosed block comment in Lean source")
    require(not string, "Unclosed string literal in Lean source")
    return "".join(out)


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    raw = path.read_text(encoding="utf-8")
    require(PATH_LEAK not in raw, f"Absolute home path leak in {path.name}")
    code = strip_comments_lexical(raw)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        if m is not None:
            require(False, f"Forbidden token {m.group(0)!r} ({pat!r}) in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1).replace("«", "").replace("»", "")
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )
    for kind, decl in re.findall(
        r"^\s*(?:noncomputable\s+|protected\s+)*(theorem|def|abbrev|structure|inductive)\s+([^\s:(\[{⦃]+)",
        code,
        re.M,
    ):
        clean_decl = decl.split(".{")[0].rstrip(".")
        check_decl_name_hygiene(clean_decl, f"{path.name} ({kind})")
    # Gate 2: reject public theorems with `_h...` unused-style binders in signature headers.
    for header in re.findall(r"\btheorem\s+(.*?)(?::=|\bwhere\b)", code, re.S):
        m_u = re.search(r"[(\{⦃]\s*(?:[^\s:()\[\]{}⦃⦄]+\s+)*(_[A-Za-z][A-Za-z0-9_']*)\b", header)
        if m_u is not None:
            thm_name = header.split()[0] if header.split() else "<unknown>"
            if m_u.group(1).startswith("_h"):
                require(False, f"Forbidden Gate 2 underscore premise {m_u.group(1)!r} on theorem {thm_name} in {path.name}")


def _resolve_lake_dir() -> Path | None:
    local_lake = LEAN_ROOT / ".lake"
    if local_lake.is_dir():
        return local_lake
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "rev-parse", "--path-format=absolute", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        common_root = Path(proc.stdout.strip()).parent
        cand = common_root / "experiments/integrated-correction/general-framework/generative-basis/lean/.lake"
        if cand.is_dir():
            return cand
    return None


def _lean_stdlib_dir() -> Path:
    proc = subprocess.run(
        ["lean", f"+{TOOLCHAIN}", "--print-libdir"],
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"lean +{TOOLCHAIN} --print-libdir failed: {proc.stderr}")
    return Path(proc.stdout.strip())


def run_lean_cmd(
    args: list[str],
    extra_lean_path: Path | None = None,
    include_mathlib_packages: bool = True,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    threads = env.get("LEAN_NUM_THREADS", "1")
    env["LEAN_NUM_THREADS"] = threads
    env["BECOMING_LEAN_THREADS"] = env.get("BECOMING_LEAN_THREADS", threads)
    env["BECOMING_LEAN_SLOTS"] = env.get("BECOMING_LEAN_SLOTS", "1")
    env["BECOMING_JOBS"] = env.get("BECOMING_JOBS", "1")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    paths: list[str] = []
    if extra_lean_path is not None:
        paths.append(str(extra_lean_path))
    lake_dir = _resolve_lake_dir()
    if lake_dir is not None:
        build_lib = lake_dir / "build" / "lib" / "lean"
        if build_lib.is_dir():
            paths.append(str(build_lib))
        if include_mathlib_packages:
            for pkg_lib in sorted(lake_dir.glob("packages/*/.lake/build/lib/lean")):
                if pkg_lib.is_dir():
                    paths.append(str(pkg_lib))
    paths.append(str(_lean_stdlib_dir()))
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = ":".join(paths)
    cmd = ["lean", f"+{TOOLCHAIN}", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def check_anti_drift_on_package() -> dict[str, int]:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

    lean_files: list[tuple[str, str]] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
    theorems = gates.scan_theorems(lean_files)
    decls = gates.scan_declarations(lean_files)
    u_hits = gates.find_underscore_premises(theorems)
    require(not u_hits, f"Gate 2 unused underscore premises: {sorted(u_hits)}")
    fw2_hits = gates.find_empty_firewall2(theorems)
    require(not fw2_hits, f"Gate 3a empty Firewall-2 signatures: {fw2_hits}")
    tup_hits = gates.find_tuple_conjunctions(theorems)
    require(not tup_hits, f"Gate 3b pure tuple conjunctions: {sorted(tup_hits)}")
    fw_bp = gates.find_new_firewall_boilerplate(decls)
    require(not fw_bp, f"Gate 3c firewall boilerplate declarations: {sorted(fw_bp)}")
    root_text = (HERE / "FiniteSampleNonlinearDiscovery.lean").read_text(encoding="utf-8")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require(
        bool(gates.LIMITATION_RE.search(SCOPE + "\n" + root_text[:4000])),
        "Gate 4 missing explicit limitations / failure walls",
    )
    return {"theorems": len(theorems), "declarations": len(decls)}


def is_compiler_helper(name: str, kind: str, has_decl_range: bool, parent_is_induct: bool) -> bool:
    if kind in ("ctor", "recursor"):
        return True
    if has_decl_range:
        return False
    if parent_is_induct and any(name.endswith(sfx) for sfx in COMPILER_SUFFIXES):
        return True
    if any(mark in name for mark in INTERNAL_SPLITTER_MARKERS):
        return True
    return False


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    extra_lean_paths: list[Path] | None = None,
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` under dotted path and audit via Lean kernel."""
    scan_source(source_path, forbidden_imports)
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_fsd1_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lp = ":".join([str(tmp_dir)] + [str(p) for p in (extra_lean_paths or [])])
        include_mathlib = "Mathlib" not in forbidden_imports
        comp = run_lean_cmd(
            ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
            extra_lean_path=Path(lp),
            include_mathlib_packages=include_mathlib,
        )
        require(
            comp.returncode == 0,
            f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )
        require(
            "warning:" not in (comp.stdout + comp.stderr).lower(),
            f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
        )

        safe_tag = "_".join(parts)
        audit_driver = tmp_dir / f"{safe_tag}EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Meta.Basic
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module {mod_name}"
  if h : idx.toNat < env.header.moduleData.size then
    for imp in (env.header.moduleData[idx.toNat]'h).imports do
      IO.println s!"AUDIT_IMPORT\\t{{imp.module}}"
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  let mut visited : Array Bool := Array.replicate env.header.moduleNames.size false
  let mut queue : List Nat := [idx.toNat]
  visited := visited.set! idx.toNat true
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if hcur : cur < env.header.moduleData.size then
        for imp in (env.header.moduleData[cur]'hcur).imports do
          if let some ni := nameToIdx.find? imp.module then
            if hni : ni < visited.size then
              if !visited[ni]'hni then
                visited := visited.set! ni true
                IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
                queue := ni :: queue
          else
            IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
  for (name, cinfo) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some idx then
      let axs ← liftCoreM <| Lean.collectAxioms name
      let dr ← liftCoreM <| findDeclarationRanges? name
      let parentIsInduct : Bool :=
        match env.find? name.getPrefix with
        | some (.inductInfo _) => true
        | _ =>
          match env.find? name.getPrefix.getPrefix with
          | some (.inductInfo _) => true
          | _ => false
      let isExt := Lean.isExtern env name
      let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
      let isUns := cinfo.isUnsafe
      let axStr := String.intercalate "," (axs.toList.map Name.toString)
      if let .thmInfo info := cinfo then
        if !name.isInternal && dr.isSome then
          liftTermElabM do
            lambdaTelescope info.value fun args body => do
              for arg in args do
                let decl ← arg.fvarId!.getDecl
                if (← isProp decl.type) && !body.containsFVar arg.fvarId! then
                  unless ← args.anyM (fun other => do return (← inferType other).containsFVar arg.fvarId!) do
                    throwError "unused theorem premise: {{name}} : {{decl.userName}}"
      let kind := match cinfo with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
      IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInduct}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
            encoding="utf-8",
        )
        proc = run_lean_cmd(
            [str(audit_driver)],
            extra_lean_path=Path(lp),
            include_mathlib_packages=include_mathlib,
        )
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed on {source_path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        header_imports: list[str] = []
        transitive_imports: set[str] = set()
        authored_theorems: dict[str, list[str]] = {}
        authored_defs: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        total_env_constants = 0
        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                header_imports.append(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Kernel header import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_TRANS_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                transitive_imports.add(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Transitive kernel import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_CONST\t"):
                total_env_constants += 1
                parts_c = line.split("\t")
                require(len(parts_c) == 9, f"Malformed AUDIT_CONST line: {line}")
                _, kind, name, dr_str, pind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts_c
                has_dr = dr_str == "true"
                parent_is_induct = pind_str == "true"
                require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
                require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
                require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
                axs = sorted([a for a in ax_str.split(",") if a])
                require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
                if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                    extra = set(axs) - set(allowed_compiler)
                    require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name}")
                    compiler_helpers[name] = axs
                else:
                    check_decl_name_hygiene(name, f"{source_path.name} kernel {kind}")
                    extra = set(axs) - set(allowed_authored)
                    require(
                        not extra,
                        f"Disallowed axioms {sorted(extra)} on authored {kind} {name} (allowed={sorted(allowed_authored)})",
                    )
                    if kind == "theorem":
                        authored_theorems[name] = axs
                    else:
                        authored_defs[name] = axs

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")

        return {
            "header_imports": sorted(header_imports),
            "transitive_import_count": len(transitive_imports),
            "total_env_constants": total_env_constants,
            "authored_theorem_count": len(authored_theorems),
            "authored_def_and_type_count": len(authored_defs),
            "compiler_helper_count": len(compiler_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "declarations": (
                [{"name": k, "kind": "theorem", "axioms": v} for k, v in sorted(authored_theorems.items())]
                + [{"name": k, "kind": "definition", "axioms": v} for k, v in sorted(authored_defs.items())]
            ),
            "authored_union_axioms": sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
            ),
            "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
        }


def run_tampers(force_static_only: bool = False) -> bool:
    tamper_script = HERE / "test_finite_sample_nonlinear_discovery_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
        threads = env.get("LEAN_NUM_THREADS", "1")
        env["LEAN_NUM_THREADS"] = threads
        env["BECOMING_LEAN_THREADS"] = env.get("BECOMING_LEAN_THREADS", threads)
        env["BECOMING_LEAN_SLOTS"] = env.get("BECOMING_LEAN_SLOTS", "1")
        env["BECOMING_JOBS"] = env.get("BECOMING_JOBS", "1")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-W", "error", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def run_static_only() -> int:
    root_path = HERE / "FiniteSampleNonlinearDiscovery.lean"
    require(root_path.exists(), f"Missing {root_path}")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require("NEVER_CERTIFIED_BY_FINITE_LOGS" in SCOPE, "Gate 4 SCOPE missing finite-logs wall")
    scanned: list[str] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.exists(), f"Missing {spec['rel']}")
        is_l1 = spec["layer"] == "L1"
        forb = CORE_FORBIDDEN_IMPORTS if is_l1 else PHASE_FORBIDDEN_IMPORTS
        scan_source(src_path, forb)
        scanned.append(spec["mod"])
    gate_counts = check_anti_drift_on_package()
    tampers_ok = run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "static-only",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "scanned_modules": scanned,
        "anti_drift_theorems": gate_counts["theorems"],
        "anti_drift_declarations": gate_counts["declarations"],
        "exact_lean": 0,
    }, ensure_ascii=False, indent=2))
    return 0


def run_l1_only(skip_tampers: bool = False) -> int:
    """Phase 1 safe L1-only compile & kernel audit of `SampleRankDriftCone` (`[]` axioms, zero Mathlib)."""
    l1_spec = MODULE_SPECS[0]
    require(l1_spec["layer"] == "L1", "First MODULE_SPECS entry must be L1")
    src_path = LEAN_ROOT / l1_spec["rel"]
    require(src_path.exists(), f"Missing {src_path}")
    with tempfile.TemporaryDirectory(prefix="_fsd1_l1_olean_", dir=str(HERE)) as shared_td:
        audit = compile_and_audit_module(
            src_path,
            l1_spec["mod"],
            allowed_authored=frozenset(),
            allowed_compiler=frozenset({"propext"}),
            forbidden_imports=CORE_FORBIDDEN_IMPORTS,
            expected_theorems=l1_spec["expected"],
            staging_dir=Path(shared_td),
        )
    tampers_ok = False if skip_tampers else run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "l1-only",
        "status": "passed",
        "module": l1_spec["mod"],
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "authored_theorem_count": audit["authored_theorem_count"],
        "authored_def_and_type_count": audit["authored_def_and_type_count"],
        "total_env_constants": audit["total_env_constants"],
        "authored_union_axioms": audit["authored_union_axioms"],
        "compiler_helpers_with_axioms": audit["compiler_helpers_with_axioms"],
        "transitive_import_count": audit["transitive_import_count"],
        "sha256": sha256_file(src_path),
    }, ensure_ascii=False, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument("--static-only", action="store_true", help="Run lexical/import scan + non-Lean tampers without invoking Lean")
    ap.add_argument("--l1-only", action="store_true", help="Phase 1: compile & kernel-audit L1 SampleRankDriftCone ONLY (zero Mathlib)")
    args = ap.parse_args()

    if args.l1_only:
        return run_l1_only(skip_tampers=args.skip_tampers)

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only()

    root_path = HERE / "FiniteSampleNonlinearDiscovery.lean"
    out_path = RECEIPT_FILE
    require(root_path.exists(), f"Missing {root_path}")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require("NEVER_CERTIFIED_BY_FINITE_LOGS" in SCOPE, "Gate 4 SCOPE missing finite-logs wall")
    scan_source(root_path, PHASE_FORBIDDEN_IMPORTS)
    check_anti_drift_on_package()

    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_fsd1_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            is_l1 = spec["layer"] == "L1"
            forb = CORE_FORBIDDEN_IMPORTS if is_l1 else PHASE_FORBIDDEN_IMPORTS
            scan_source(src_path, forb)
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset() if is_l1 else STANDARD_AXIOMS,
                allowed_compiler=frozenset({"propext"}) if is_l1 else STANDARD_AXIOMS,
                forbidden_imports=forb,
                expected_theorems=spec["expected"],
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core" if is_l1 else "L2-mathlib-discovery",
                "axiom_policy": (
                    "zero-axiom-authored (Init-only; zero transitive Mathlib)"
                    if is_l1
                    else "standard-mathlib"
                ),
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

    tampers_ok = False if args.skip_tampers else run_tampers()

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": bool(sys.flags.optimize),
            "tampers_checked": tampers_ok,
            "total_authored_theorems": total_thms,
            "total_authored_declarations": total_thms + total_defs,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "bridge_module": PACKAGE,
        "row": "FSD1",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_out,
        "total_authored_theorems": total_thms,
        "total_authored_declarations": total_thms + total_defs,
    }
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
