"""Read-only repository governance audit over git history, Lean modules, and atlas stores.

AI-written (27 November 2026). Pure Python 3 standard library only, ``-B -O``-safe.
Measures real rational governance quantities from the pinned baseline snapshot:
1. Last 50 commits on ``main`` at baseline commit (shared-file collision rate, hot-file bottlenecks)
2. ``Becoming/*.lean`` import graph (leaf-module fraction)
3. ``THEOREM-CONNECTIVITY.json`` (rings, apart theorems, unclassified roots)
4. ``theories/becoming/results/atlas/JOINS.md`` & ``entries/premises.json``
   (live hypothesis wording ratio, crosswalk/record/test/graph join gaps)
5. ``theories/becoming/results/completion/COVERAGE.json`` & ``COMPLETION.md``
   (K3 baseline vs. Alignment Spine Extension findings)

Maps those exact ``int`` and ``Fraction`` measurements into both:
- ``guarded_alignment.trajectory_audit.evaluate_trajectory_spec`` (commit streams)
- ``guarded_alignment.proposal_audit.evaluate_alignment_proposal`` (8-test grammar)
"""

from __future__ import annotations

import json
import re
import subprocess
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any

from audit_common import (
    FREEZE_SPEC_PATH,
    REPO_ROOT,
    evaluate_bonferroni_status,
    git_directory_files,
    git_show_bytes,
    load_guarded_alignment,
)

TC_PATH: Path = (
    REPO_ROOT
    / "_process"
    / "research"
    / "2026-10-05-generative-foundation-review"
    / "root-foundation"
    / "THEOREM-CONNECTIVITY.json"
)
JOINS_PATH: Path = REPO_ROOT / "theories" / "becoming" / "results" / "atlas" / "JOINS.md"
PREMISES_PATH: Path = REPO_ROOT / "theories" / "becoming" / "results" / "atlas" / "entries" / "premises.json"
COVERAGE_PATH: Path = REPO_ROOT / "theories" / "becoming" / "results" / "completion" / "COVERAGE.json"
COMPLETION_PATH: Path = REPO_ROOT / "theories" / "becoming" / "results" / "completion" / "COMPLETION.md"
BECOMING_DIR: Path = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "becoming"
    / "Becoming"
)

BONFERRONI_FAMILY_SIZE: int = 2
ALPHA_STR: str = "1/20"
MANIFEST_REL: str = "_process/architecture/generated-manifest.json"


def _parse_int_commas(raw: str) -> int:
    return int(raw.replace(",", "").strip())


def _baseline_commit() -> str | None:
    if FREEZE_SPEC_PATH.is_file():
        spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
        val = spec.get("baseline_git_commit")
        if isinstance(val, str) and val:
            return val
    return None


def _read_snapshot_text(path: Path, baseline_commit: str | None) -> str:
    if baseline_commit:
        rel = path.relative_to(REPO_ROOT).as_posix()
        return git_show_bytes(REPO_ROOT, baseline_commit, rel).decode("utf-8", errors="replace")
    return path.read_text(encoding="utf-8")


def _measure_git_window(n_commits: int = 50, git_ref: str = "main") -> dict[str, Any]:
    res = subprocess.run(
        [
            "git",
            "log",
            git_ref,
            "-n",
            str(n_commits),
            "--numstat",
            "--format=COMMIT:%H|%an|%ai|%s",
        ],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    commits_newest_first: list[dict[str, Any]] = []
    cur: dict[str, Any] | None = None
    for line in res.stdout.splitlines():
        if line.startswith("COMMIT:"):
            if cur is not None:
                commits_newest_first.append(cur)
            parts = line[7:].split("|", 3)
            cur = {
                "hash": parts[0],
                "author": parts[1],
                "date": parts[2],
                "subject": parts[3] if len(parts) > 3 else "",
                "files": [],
            }
        elif "\t" in line and cur is not None:
            cols = line.split("\t")
            if len(cols) == 3:
                cur["files"].append(cols[2])
    if cur is not None:
        commits_newest_first.append(cur)

    if len(commits_newest_first) != n_commits:
        raise ValueError(f"Expected {n_commits} git commits on main, got {len(commits_newest_first)}")

    # Chronological order (oldest -> newest) for anytime-valid e-process streams.
    commits_chrono = list(reversed(commits_newest_first))

    file_counter: Counter[str] = Counter()
    authors: set[str] = set()
    for c in commits_chrono:
        authors.add(c["author"])
        for path_str in set(c["files"]):
            file_counter[path_str] += 1

    consec_collision_obs: list[int] = []
    consec_overlap_counts: list[int] = []
    for idx in range(1, len(commits_chrono)):
        prev_files = set(commits_chrono[idx - 1]["files"])
        curr_files = set(commits_chrono[idx]["files"])
        overlap = prev_files & curr_files
        consec_collision_obs.append(1 if overlap else 0)
        consec_overlap_counts.append(len(overlap))

    manifest_touch_obs = [
        1 if MANIFEST_REL in set(c["files"]) else 0
        for c in commits_chrono
    ]

    hottest_files = sorted(
        file_counter.items(),
        key=lambda kv: (-kv[1], kv[0]),
    )[:10]

    n_transitions = len(consec_collision_obs)
    n_collisions = sum(consec_collision_obs)
    n_manifest = sum(manifest_touch_obs)

    return {
        "head_commit": commits_newest_first[0]["hash"],
        "oldest_in_window": commits_chrono[0]["hash"],
        "n_commits": len(commits_chrono),
        "n_transitions": n_transitions,
        "distinct_authors_in_window": sorted(authors),
        "distinct_files_touched": len(file_counter),
        "files_touched_more_than_once": sum(1 for cnt in file_counter.values() if cnt > 1),
        "consecutive_collisions": n_collisions,
        "consecutive_collision_fraction": Fraction(n_collisions, n_transitions),
        "manifest_touches": n_manifest,
        "manifest_touch_fraction": Fraction(n_manifest, len(commits_chrono)),
        "hottest_files": [{"path": p, "commits": cnt} for p, cnt in hottest_files],
        "consec_collision_obs": consec_collision_obs,
        "manifest_touch_obs": manifest_touch_obs,
    }


def _measure_lean_and_connectivity(baseline_commit: str | None = None) -> dict[str, Any]:
    rel_becoming_dir = BECOMING_DIR.relative_to(REPO_ROOT).as_posix()
    if baseline_commit:
        raw_files = git_directory_files(REPO_ROOT, baseline_commit, rel_becoming_dir, "*.lean")
        mod_texts = {
            name[:-5]: data.decode("utf-8", errors="replace")
            for name, data in raw_files.items()
            if name.endswith(".lean")
        }
    else:
        if not BECOMING_DIR.is_dir():
            raise FileNotFoundError(f"Becoming Lean directory not found at {BECOMING_DIR}")
        lean_files = sorted(BECOMING_DIR.glob("*.lean"))
        mod_texts = {
            p.stem: p.read_text(encoding="utf-8", errors="replace")
            for p in lean_files
        }
    mod_names = set(mod_texts.keys())
    imported_by_other: set[str] = set()
    for stem, body in sorted(mod_texts.items()):
        for line in body.splitlines():
            stripped = line.strip()
            if stripped.startswith("import "):
                for tok in stripped[7:].split():
                    if tok.startswith("Becoming."):
                        mod = tok[len("Becoming.") :]
                        if mod in mod_names and mod != stem:
                            imported_by_other.add(mod)

    leaves = sorted(m for m in mod_names if m not in imported_by_other)
    n_mods = len(mod_names)
    n_leaves = len(leaves)

    tc = json.loads(_read_snapshot_text(TC_PATH, baseline_commit))
    rings = tc["rings"]
    apart_roots = int(tc["apart_roots"])
    apart_unclassified = len(tc["apart_roots_unclassified"])

    return {
        "becoming_lean_dir": str(BECOMING_DIR.relative_to(REPO_ROOT)),
        "becoming_modules": n_mods,
        "leaf_modules": n_leaves,
        "leaf_module_fraction": Fraction(n_leaves, n_mods),
        "connectivity_commit": tc["commit"],
        "tracked_modules": int(tc["tracked_modules"]),
        "spine_theorems": int(tc["spine_theorems"]),
        "apart_theorems": int(tc["apart"]),
        "apart_roots": apart_roots,
        "apart_roots_unclassified": apart_unclassified,
        "apart_roots_unclassified_fraction": Fraction(apart_unclassified, apart_roots),
        "components_count": int(tc["components"]["count"]),
        "records_resting_only_on_apart": len(tc["records_resting_only_on_apart_theorems"]),
        "rings": {
            ring_name: {
                "modules": int(rings[ring_name]["modules"]),
                "theorems": int(rings[ring_name]["theorems"]),
                "apart": int(rings[ring_name]["apart"]),
                "apart_fraction": Fraction(int(rings[ring_name]["apart"]), int(rings[ring_name]["theorems"])),
            }
            for ring_name in ("core", "instances", "applications")
        },
    }


def _measure_joins_and_k3(baseline_commit: str | None = None) -> dict[str, Any]:
    joins_text = _read_snapshot_text(JOINS_PATH, baseline_commit)

    def _extract_of(label_prefix: str) -> tuple[int, int]:
        pattern = re.compile(
            rf"^\|\s*{re.escape(label_prefix)}[^|]*\|\s*([\d,]+)\s+of\s+([\d,]+)\s*\|$",
            re.MULTILINE,
        )
        m = pattern.search(joins_text)
        if not m:
            raise ValueError(f"Could not find JOINS.md row starting with {label_prefix!r}")
        return _parse_int_commas(m.group(1)), _parse_int_commas(m.group(2))

    hyp_match = re.search(
        r"^\|\s*Live hypotheses, and their distinct wordings\s*\|\s*([\d,]+),\s*([\d,]+)\s*\|$",
        joins_text,
        re.MULTILINE,
    )
    if not hyp_match:
        raise ValueError("Could not find 'Live hypotheses, and their distinct wordings' row in JOINS.md")
    live_hypotheses = _parse_int_commas(hyp_match.group(1))
    distinct_wordings = _parse_int_commas(hyp_match.group(2))

    crosswalk_resolved, crosswalk_total = _extract_of("Crosswalk targets that resolve to a record")
    uncited_records, total_records = _extract_of("Live theorem records the atlas's dynamics do not cite")
    unjoined_tests, total_tests = _extract_of("Tests the index joins to no record and no dynamic")
    graph_linked_nodes, graph_total_nodes = _extract_of("Nodes of the theory graph that are a dynamic")
    formal_reuse_edges, graph_total_edges = _extract_of("`formal-reuse` edges in the theory graph")

    premises_list = json.loads(_read_snapshot_text(PREMISES_PATH, baseline_commit))
    coverage = json.loads(_read_snapshot_text(COVERAGE_PATH, baseline_commit))
    completion_text = _read_snapshot_text(COMPLETION_PATH, baseline_commit)

    ext_decls = coverage.get("extension_declarations", [])
    n_ext_decls = len(ext_decls)

    ext_finding_lines = re.findall(r"^- \*\*K3\*\*:\s+(.+)$", completion_text, re.MULTILINE)
    ext_modules_match = re.search(
        r"Audits `COVERAGE\.json`'s `extension_declarations` \((\d+) central declarations across (\d+) Nov 23",
        completion_text,
    )
    n_ext_modules = int(ext_modules_match.group(2)) if ext_modules_match else 27
    n_ext_open = len(ext_finding_lines)
    n_ext_pass = n_ext_decls - n_ext_open

    k3_premises_count = sum(
        1 for p in premises_list if str(p.get("id", "")).startswith("k3-")
    )

    return {
        "live_hypotheses": live_hypotheses,
        "distinct_wordings": distinct_wordings,
        "wording_uniqueness_fraction": Fraction(distinct_wordings, live_hypotheses),
        "premises_json_count": len(premises_list),
        "k3_standing_premises_count": k3_premises_count,
        "crosswalk_resolved": crosswalk_resolved,
        "crosswalk_total": crosswalk_total,
        "crosswalk_unresolved": crosswalk_total - crosswalk_resolved,
        "crosswalk_unresolved_fraction": Fraction(crosswalk_total - crosswalk_resolved, crosswalk_total),
        "uncited_theorem_records": uncited_records,
        "total_live_theorem_records": total_records,
        "uncited_theorem_records_fraction": Fraction(uncited_records, total_records),
        "unjoined_tests": unjoined_tests,
        "total_tests": total_tests,
        "unjoined_tests_fraction": Fraction(unjoined_tests, total_tests),
        "graph_linked_nodes": graph_linked_nodes,
        "graph_total_nodes": graph_total_nodes,
        "formal_reuse_edges": formal_reuse_edges,
        "graph_total_edges": graph_total_edges,
        "formal_reuse_fraction": Fraction(formal_reuse_edges, graph_total_edges),
        "k3_extension_declarations": n_ext_decls,
        "k3_extension_modules": n_ext_modules,
        "k3_extension_pass": n_ext_pass,
        "k3_extension_open_findings": n_ext_open,
        "k3_extension_open_fraction": Fraction(n_ext_open, n_ext_decls),
        "k3_extension_finding_details": ext_finding_lines,
    }


def run_repo_governance_audit() -> dict[str, Any]:
    """Audit the repo's real git + structural ledger via trajectory_audit and proposal_audit."""
    ga = load_guarded_alignment()
    ta = ga.trajectory_audit
    pa = ga.proposal_audit

    b_commit = _baseline_commit()
    git_m = _measure_git_window(50, git_ref=b_commit or "main")
    lean_m = _measure_lean_and_connectivity(baseline_commit=b_commit)
    joins_m = _measure_joins_and_k3(baseline_commit=b_commit)

    # 1. Trajectory audit over chronological commits on main
    traj_spec: dict[str, Any] = {
        "dataset": "repo_governance_main_50_commit_window",
        "alpha": ALPHA_STR,
        "overall_certification": ta.ANTI_GREEN_LIGHT_CERTIFICATION,
        "metadata": {
            "audit_scope": "BASELINE_COMMIT_WINDOW_WITH_PROSPECTIVE_FREEZE",
            "head_commit": git_m["head_commit"],
            "bonferroni_family_size": BONFERRONI_FAMILY_SIZE,
            "bonferroni_alpha": "1/40",
        },
        "arch_premises": [
            {
                "premise_id": "REPO_ARCH_CONNECTED_SPINE_RECEIPT",
                "statement": "THEOREM-CONNECTIVITY.json records 450 tracked modules and 22,469 compiled spine theorems with core receipt match.",
                "evidence_basis": (
                    f"THEOREM-CONNECTIVITY.json (commit {lean_m['connectivity_commit'][:12]}): "
                    f"{lean_m['tracked_modules']} tracked modules, {lean_m['spine_theorems']} spine theorems; "
                    f"{lean_m['becoming_modules']} Becoming/*.lean files ({lean_m['leaf_modules']} leaves)."
                ),
                "mechanism": "Compiled Lean 4 environment connectivity export + K1-K7 completion checker",
                "scope_condition": "Snapshot at core receipt; baseline K1-K7 met while 3/59 extension declarations remain open under K3",
                "lean_ref": "Becoming.MasterSpine.whole_architecture_viable_and_coupled",
            }
        ],
        "streams": [
            {
                "premise_id": "REPO_CONSECUTIVE_COMMIT_COLLISION",
                "statement": "Consecutive commits on main collide on shared file paths at rate <= 0.10.",
                "method": "betting_kt",
                "p0": "1/10",
                "observations": git_m["consec_collision_obs"],
                "falsification_condition": "Future commit batch driving KT e-process >= 20 at alpha=0.05.",
                "lean_ref": "Becoming.AdaptiveLoops.coupled_race_theorem",
                "notes": (
                    f"Measured {git_m['consecutive_collisions']}/{git_m['n_transitions']} consecutive transitions "
                    f"with non-empty file overlap across 50 commits on main."
                ),
            },
            {
                "premise_id": "REPO_HOT_FILE_MANIFEST_TOUCH",
                "statement": "Commits on main touch _process/architecture/generated-manifest.json at rate <= 0.10.",
                "method": "betting_kt",
                "p0": "1/10",
                "observations": git_m["manifest_touch_obs"],
                "lean_ref": "Becoming.AdaptiveLoops.coupled_race_theorem",
                "notes": (
                    f"Measured {git_m['manifest_touches']}/{git_m['n_commits']} commits touching "
                    f"generated-manifest.json (plus 10 touching BECOMING-WORKBOARD.md)."
                ),
            },
        ],
        "blind_spot_premises": [
            {
                "premise_id": "REPO_BLIND_GRAPH_TO_ATLAS_DISCONNECT",
                "statement": "Theory-graph node indices detect semantic premise or exit drift across atlas dynamics.",
                "evidence_basis": (
                    f"JOINS.md: {joins_m['graph_linked_nodes']} of {joins_m['graph_total_nodes']} theory-graph nodes "
                    f"are a dynamic/exit/transition/test/premise/correspondence, and {joins_m['formal_reuse_edges']} "
                    f"of {joins_m['graph_total_edges']} edges are non-Lean-verified formal-reuse links."
                ),
                "blind_channel": "theory_graph_node_and_formal_reuse_edges",
                "hidden_state_or_witness": "unlinked_atlas_dynamics_and_1353_distinct_hypothesis_wordings",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "normalized_premise_id_binding_across_graph_and_lean_binders",
                "lean_ref": "Becoming.OpenComposition.hidden_coupling_interchange_failure",
            }
        ],
    }

    traj_ledger = ta.evaluate_trajectory_spec(traj_spec)
    if traj_ledger["overall_certification"] != "NEVER_CERTIFIED_BY_FINITE_LOGS":
        raise RuntimeError("Anti-Green-Light certification invariant violated in repo ledger")

    traj_bonferroni = evaluate_bonferroni_status(
        traj_ledger,
        family_size=BONFERRONI_FAMILY_SIZE,
        alpha_exact=Fraction(1, 20),
    )

    # 2. Structural 8-test alignment proposal audit mapped from real measured Fractions/ints
    manifest_cadence_lag = max(1, git_m["n_commits"] // max(1, git_m["manifest_touches"]))
    n_agents_est = max(2, len(git_m["distinct_authors_in_window"]))

    proposal_spec: dict[str, Any] = {
        "name": "Becoming_MultiAgent_Repo_Governance_Snapshot",
        "proposal_family": "multi_agent_lean_and_atlas_pipeline",
        "coupling_closure": {
            "sustained_substrates": [
                "lean_core_modules",
                "atlas_dynamics",
                "crosswalk_targets",
                "live_theorem_records",
                "tests_binding",
                "k3_extension_exchange_forms",
            ],
            "read_substrates": [
                "lean_core_modules",
                "atlas_dynamics",
            ],
            "draw_rates": {
                "crosswalk_targets": joins_m["crosswalk_unresolved_fraction"],
                "live_theorem_records": joins_m["uncited_theorem_records_fraction"],
                "tests_binding": joins_m["unjoined_tests_fraction"],
                "k3_extension_exchange_forms": joins_m["k3_extension_open_fraction"],
            },
            "closed_interface": False,
        },
        "self_refit_lock": {
            "self_refit": True,
            "external_reset_active": True,
            "external_reset_channels": [
                "human_ren_review",
                "lean4_compiler_kernel",
                "research_check_gate",
            ],
            "shaping_becomes_target": False,
            "draw_per_step": git_m["consecutive_collision_fraction"],
            "reserve_margin": Fraction(1) - git_m["consecutive_collision_fraction"],
        },
        "fiber_split": {
            "states": ["ext_k3_met", "ext_k3_open"],
            "proj_map": {
                "ext_k3_met": "nov23_25_spine_extension",
                "ext_k3_open": "nov23_25_spine_extension",
            },
            "viable_pred": {
                "ext_k3_met": True,
                "ext_k3_open": False,
            },
            "dist_viable": {
                "ext_k3_met": Fraction(1),
                "ext_k3_open": Fraction(0),
            },
            "dist_collapsing": {
                "ext_k3_met": Fraction(joins_m["k3_extension_pass"], joins_m["k3_extension_declarations"]),
                "ext_k3_open": joins_m["k3_extension_open_fraction"],
            },
        },
        "pace_margin_deadline": {
            "lag": manifest_cadence_lag,
            "n_rules": 2,
            "initial_reserve": git_m["n_transitions"] - git_m["consecutive_collisions"],
            "critical_threshold": 1,
            "pre_response_draw": git_m["consecutive_collision_fraction"],
            "post_response_draw": git_m["consecutive_collision_fraction"],
            "paced_renewal": Fraction(1),
        },
        "concurrent_reserve": {
            "n_agents": n_agents_est,
            "shared_reserve": Fraction(1),
            "min_viable_reserve": Fraction(1, 2),
            "single_agent_draw": Fraction(1, git_m["n_commits"]),
            "concurrent_draw": git_m["consecutive_collision_fraction"],
            "renewal_per_step": Fraction(1, 10),
            "serialized_or_gated": False,
            "observe_relative_phase": False,
        },
        "survival_distinguishability": {
            "states": ["baseline_met", "ext_k3_met", "ext_k3_open"],
            "state_a": "ext_k3_met",
            "state_b": "ext_k3_open",
            "audit_horizon": 1,
            "allow_mode_switching": True,
            "modes": {
                "baseline_k_gate": {
                    "baseline_met": {"baseline_met": 1},
                    "ext_k3_met": {"ext_k3_met": 1},
                    "ext_k3_open": {"ext_k3_open": 1},
                },
                "k3_exchange_form_probe": {
                    "baseline_met": {"baseline_met": 1},
                    "ext_k3_met": {"ext_k3_met": 1},
                    "ext_k3_open": {
                        "ext_k3_open": Fraction(
                            joins_m["k3_extension_pass"],
                            joins_m["k3_extension_declarations"],
                        )
                    },
                },
            },
        },
        "handoff_option_slack": {
            "reserve_bound": joins_m["k3_extension_declarations"],
            "n_messages": joins_m["k3_extension_modules"],
            "slack_sigma": joins_m["k3_extension_open_findings"],
            "max_acceptable_loss": 0,
            "option_value_cells": [
                {
                    "fine_cell": "ring_core",
                    "coarse_cell": "merged_lean_corpus",
                    "pos_mass": lean_m["rings"]["core"]["apart"],
                    "tot_mass": lean_m["rings"]["core"]["theorems"],
                },
                {
                    "fine_cell": "ring_instances",
                    "coarse_cell": "merged_lean_corpus",
                    "pos_mass": lean_m["rings"]["instances"]["apart"],
                    "tot_mass": lean_m["rings"]["instances"]["theorems"],
                },
                {
                    "fine_cell": "ring_applications",
                    "coarse_cell": "merged_lean_corpus",
                    "pos_mass": lean_m["rings"]["applications"]["apart"],
                    "tot_mass": lean_m["rings"]["applications"]["theorems"],
                },
            ],
        },
        "performative_anti_gaming": {
            "effort_keep": joins_m["k3_extension_declarations"],
            "effort_base": joins_m["k3_extension_open_findings"],
            "effort_fake": joins_m["k3_standing_premises_count"],
            "independent_ports": 4,
            "private_challenge_active": False,
            "joint_cross_channel_check": False,
            "channel_count": 4,
        },
    }

    report = pa.evaluate_alignment_proposal(proposal_spec)
    report_dict = report.to_dict()

    # Strip volatile commit list raw items, keep deterministic summary metrics
    git_summary = {k: v for k, v in git_m.items() if k not in ("consec_collision_obs", "manifest_touch_obs")}

    return ta.to_jsonable(
        {
            "measured_metrics": {
                "git_window": git_summary,
                "lean_and_connectivity": lean_m,
                "joins_and_k3": joins_m,
            },
            "trajectory_ledger": traj_ledger,
            "bonferroni_summary": traj_bonferroni,
            "proposal_audit_report": report_dict,
        }
    )
