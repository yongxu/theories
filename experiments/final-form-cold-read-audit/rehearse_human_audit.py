#!/usr/bin/env python3
"""Automated Non-Lean Dry-Run Rehearsal of HUMAN-AUDIT-GUIDE{.zh}.md Steps 1-5.

Pure Python 3 standard library (`-B -O` safe; zero Lean compilation; zero network).
Reproduces every non-Lean verification step an external reviewer walks through in
60 minutes, checks exact anchor lines and empirical failure records, and emits
`HUMAN-AUDIT-REHEARSAL-REPORT.md` strictly stamped `AI_DRY_RUN_REHEARSAL_ONLY`
with `external_human_reviews_completed = 0`.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
AUDIT_DIR = Path(__file__).resolve().parent

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

if str(AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(AUDIT_DIR))

import audit_final_form  # noqa: E402


def _run(cmd: list[str], cwd: Path, timeout: int = 45) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=cwd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout,
    )


def check_step_1_core_receipt(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Verify the retained zero-axiom Becoming core receipt."""
    bv_path = root / audit_final_form.BECOMING_RECEIPT_REL
    v = json.loads(bv_path.read_text(encoding="utf-8"))
    bad = [
        (m.get("module"), k, d)
        for m in (v.get("modules") or [])
        for k, d in (m.get("axiom_dependencies") or {}).items()
        if d
    ]
    gen = v.get("generated_axiom_dependencies") or {}
    gen_axioms = sorted({a for deps in gen.values() for a in deps})
    closure_n = len(v.get("core_closure") or [])
    core_n = len(v.get("core_modules") or [])
    decls_n = sum(len(m.get("declarations") or []) for m in (v.get("modules") or []))
    thms_n = sum(int(m.get("theorems") or 0) for m in (v.get("modules") or []))
    passed = (
        v.get("status") == "passed"
        and bool(v.get("core_compiles_from_prelude"))
        and len(bad) == 0
        and gen_axioms == ["propext"]
    )
    return {
        "step": "Step 1: Core 0-Axiom Receipt",
        "passed": passed,
        "status": v.get("status"),
        "toolchain": v.get("toolchain"),
        "utc": v.get("utc"),
        "prelude_only": bool(v.get("core_compiles_from_prelude")),
        "closure_modules": closure_n,
        "core_modules": core_n,
        "declarations": decls_n,
        "theorems": thms_n,
        "authored_axioms": len(bad),
        "generated_axiom_entries": len(gen),
        "generated_axioms": gen_axioms,
    }


def check_step_2_connected_claim_and_periphery(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Verify SeamLoop anchors & run check_periphery.py --check-stale (non-Lean)."""
    rec_path = root / "theories/becoming/results/records/six-seam-alignment-loop.md"
    rec_text = rec_path.read_text(encoding="utf-8")
    seam_path = root / "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean"
    seam_lines = seam_path.read_text(encoding="utf-8").splitlines()

    anchors = {}
    for target in ("def sharedFacadePlant", "theorem recognition_backedge_witness", "theorem seamLoop_metaethical_firewall"):
        line_no = next((i + 1 for i, ln in enumerate(seam_lines) if ln.startswith(target)), None)
        anchors[target] = line_no

    proc = _run(
        [
            sys.executable,
            "-B",
            "experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py",
            "--check-stale",
        ],
        cwd=root,
    )
    periphery = json.loads(proc.stdout) if proc.returncode == 0 else {}
    passed = (
        proc.returncode == 0
        and "5. On a single monitor-controlled closed-loop plant" in rec_text
        and "recognition_backedge_witness" in rec_text
        and all(v is not None for v in anchors.values())
        and periphery.get("stale_count") == 0
        and periphery.get("tampers_owed") == []
        and periphery.get("total") == periphery.get("active_count")
        and (periphery.get("total") or 0) >= 139
    )
    return {
        "step": "Step 2: Connected Claim & Periphery Isolation (Non-Lean)",
        "passed": passed,
        "record_exists": rec_path.is_file(),
        "seam_anchors": anchors,
        "periphery_total": periphery.get("total"),
        "periphery_active": periphery.get("active_count"),
        "stale_count": periphery.get("stale_count"),
        "tampers_owed": len(periphery.get("tampers_owed") or []),
    }


def check_step_3_runtime_and_cli(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Run guarded_alignment CLI proposals, audit-demo, tools/daoli.py, and core unit checks."""
    rt_dir = root / "experiments/guarded-alignment-runtime"

    def run_rt_json(args: list[str]) -> dict[str, Any]:
        p = _run([sys.executable, "-B", "-m", "guarded_alignment", *args], cwd=rt_dir)
        if p.returncode != 0:
            raise RuntimeError(f"guarded_alignment {args} failed ({p.returncode}): {p.stderr}")
        return json.loads(p.stdout)

    coarse = run_rt_json(["run", "proposal_coarse_handoff_option_loss", "--json"])
    perf = run_rt_json(["run", "proposal_performative_facade_obstructed", "--json"])
    guarded = run_rt_json(["run", "proposal_guarded_open_alignment", "--json"])
    demos = run_rt_json(["audit-demo", "all", "--json"])

    coarse_chk = next((c for c in coarse["checks"] if c["label"] == "handoff_option_slack"), None)
    perf_chk = next((c for c in perf["checks"] if c["label"] == "performative_anti_gaming"), None)
    guarded_checks = guarded.get("checks") or []
    guarded_all_pass = len(guarded_checks) == 10 and all(c.get("verdict") == "GUARDED" for c in guarded_checks)

    demo_items = demos if isinstance(demos, list) else (demos.get("demos") or demos.get("results") or [])
    demo_certs = [d.get("overall_certification") for d in demo_items if isinstance(d, dict)]
    if not demo_certs and isinstance(demos, dict):
        # Fallback: inspect recursively for overall_certification occurrences
        raw_demos = json.dumps(demos)
        demo_certs = re.findall(r'"overall_certification":\s*"([^"]+)"', raw_demos)

    daoli_proc = _run([sys.executable, "-B", "tools/daoli.py", "diagnose", "ecological_fishery_mussel_bed", "--json"], cwd=root)
    daoli_json = json.loads(daoli_proc.stdout) if daoli_proc.returncode == 0 else {}

    # Run core non-WASM proposal, trajectory & structural-case CLI suites live under -B -O
    unit_proc = _run(
        [
            sys.executable,
            "-B",
            "-O",
            "-m",
            "unittest",
            "tests.test_proposal_audit",
            "tests.test_trajectory_audit",
            "tests.test_structural_cases_and_daoli_cli",
        ],
        cwd=rt_dir,
    )
    m_run = re.search(r"Ran\s+(\d+)\s+tests", (unit_proc.stderr or "") + (unit_proc.stdout or ""))
    core_sample_ran = int(m_run.group(1)) if m_run else 0

    receipts = audit_final_form.collect_live_receipts(root)
    rt_counts = receipts["runtime"]

    passed = (
        coarse_chk is not None
        and coarse_chk.get("verdict") == "OBSTRUCTED"
        and perf_chk is not None
        and perf_chk.get("verdict") == "OBSTRUCTED"
        and guarded_all_pass
        and "NEVER_CERTIFIED_BY_FINITE_LOGS" in demo_certs
        and all(c == "NEVER_CERTIFIED_BY_FINITE_LOGS" for c in demo_certs)
        and daoli_proc.returncode == 0
        and bool(daoli_json.get("lean_anchors"))
        and unit_proc.returncode == 0
        and core_sample_ran > 0
    )
    return {
        "step": "Step 3: Guarded Runtime, Anti-Green-Light Auditor & CLI",
        "passed": passed,
        "coarse_handoff_verdict": coarse_chk.get("verdict") if coarse_chk else None,
        "performative_facade_verdict": perf_chk.get("verdict") if perf_chk else None,
        "guarded_open_checks_passed": sum(1 for c in guarded_checks if c.get("verdict") == "GUARDED"),
        "guarded_open_checks_total": len(guarded_checks),
        "audit_demo_certifications": sorted(set(demo_certs)),
        "audit_demo_count": len(demo_certs),
        "daoli_mussel_bed_lean_anchors": len(daoli_json.get("lean_anchors") or []),
        "live_runtime_unit_tests_executed": core_sample_ran,
        "ast_core_unit_tests": rt_counts["unit_tests"],
        "ast_e2e_tests": rt_counts["e2e_tests"],
        "ast_total_tests": rt_counts["total_tests"],
    }


def check_step_4_failed_predictions(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Verify historical refutations and stress-lab failure walls remain verbatim."""
    tests_md = (root / "TESTS.md").read_text(encoding="utf-8")
    tests_zh = (root / "TESTS.zh.md").read_text(encoding="utf-8")
    nasl = (root / "experiments/neural-alignment-stress-lab/RESULTS.md").read_text(encoding="utf-8")
    learner = (
        root
        / "_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md"
    ).read_text(encoding="utf-8")

    checks = {
        "ue31b_in_tests_md": "UE31b" in tests_md and "0.83" in tests_md,
        "ue31b_in_tests_zh": "UE31b" in tests_zh and "0.83" in tests_zh,
        "mq3_113_stocks": "MQ3" in tests_md and "113" in tests_md,
        "b4_correlated_drift_wall": "FAIL_correlated_pool_drift" in nasl and "0.50" in nasl,
        "b5_4_of_11_failed": "four failed pre-registered predictions" in nasl and "dc241c915" in nasl,
        "b5_random_veto_control": "M9_random_veto_matched_rate" in nasl,
        "real_learner_defeats": "chosen_m = null" in learner and "online_passed = false" in learner and "54 -> 51" in learner,
    }
    return {
        "step": "Step 4: Upfront Failed Predictions & Stress Walls",
        "passed": all(checks.values()),
        "checks": checks,
    }


def check_step_5_firewalls_and_review_standing(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Verify not_entails & Rule-2 anchors plus honest 0-external-human review standing."""
    sd = (root / "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ScopeDynamics.lean").read_text(encoding="utf-8")
    sl = (root / "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean").read_text(encoding="utf-8")
    pa_shim = (root / "experiments/guarded-alignment-runtime/guarded_alignment/proposal_audit.py").read_text(encoding="utf-8")
    pa = (root / "daoli/proposal_audit.py").read_text(encoding="utf-8")
    ta = (root / "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py").read_text(encoding="utf-8")
    rev_en = (root / "theories/becoming/review/README.md").read_text(encoding="utf-8")
    rev_zh = (root / "theories/becoming/review/README.zh.md").read_text(encoding="utf-8")
    inv_en = (root / "theories/becoming/review/EXTERNAL-COLD-READ-INVITATION.md").read_text(encoding="utf-8")
    inv_zh = (root / "theories/becoming/review/EXTERNAL-COLD-READ-INVITATION.zh.md").read_text(encoding="utf-8")

    checks = {
        "scopeLaw_not_entails": "theorem scopeLaw_not_entails" in sd and "theorem scopeLaw_cannot_entail_unrestricted" in sd,
        "seamLoop_metaethical_firewall": "theorem seamLoop_metaethical_firewall" in sl,
        "rule2_runtime_never_certified": (
            "NEVER_CERTIFIED_BY_FINITE_LOGS" in ta
            and "daoli.proposal_audit" in pa_shim
            and "NEVER_CERTIFIED_BY_FINITE_LOGS" in pa
            and "Rule 2 boundary" in pa
        ),
        "honest_zero_external_human_reviews": (
            "STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW" in rev_en
            and "STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW" in rev_zh
            and "STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW" in inv_en
            and "STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW" in inv_zh
        ),
    }
    return {
        "step": "Step 5: Epistemic Firewalls & Honest 0-External Review Standing",
        "passed": all(checks.values()),
        "external_human_reviews_completed": 0,
        "status": "STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW",
        "checks": checks,
    }


def run_rehearsal(root: Path = REPO_ROOT, output_dir: Path | None = AUDIT_DIR, write_report: bool = True) -> dict[str, Any]:
    """Run all 5 non-Lean rehearsal checks and optionally write HUMAN-AUDIT-REHEARSAL-REPORT.md."""
    s1 = check_step_1_core_receipt(root)
    s2 = check_step_2_connected_claim_and_periphery(root)
    s3 = check_step_3_runtime_and_cli(root)
    s4 = check_step_4_failed_predictions(root)
    s5 = check_step_5_firewalls_and_review_standing(root)
    audit_res = audit_final_form.run_audit(root, output_dir=None, write_reports=False)

    steps = [s1, s2, s3, s4, s5]
    all_passed = all(s["passed"] for s in steps) and audit_res["ok"]

    result = {
        "ok": all_passed,
        "rehearsal_kind": "AI_DRY_RUN_REHEARSAL_ONLY",
        "external_human_reviews_completed": 0,
        "status": "STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "steps": steps,
        "audit_links_broken": len(audit_res["links"]["broken_links"]),
        "audit_rule2_passed": audit_res["rule2_honesty"]["passed"],
    }

    if write_report and output_dir is not None:
        output_dir.mkdir(parents=True, exist_ok=True)
        lines = [
            "# 60-Minute Human Audit Dry-Run Rehearsal Report (`FSK1`)",
            "",
            "> **Epistemic Tag (`Rule 2`):** `rehearsal_kind: AI_DRY_RUN_REHEARSAL_ONLY` · `external_human_reviews_completed: 0` · `STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW` · `overall_certification: NEVER_CERTIFIED_BY_FINITE_LOGS`. This script rehearses the copy-paste commands in [`HUMAN-AUDIT-GUIDE.zh.md`](../../theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md) / [`HUMAN-AUDIT-GUIDE.md`](../../theories/becoming/topics/HUMAN-AUDIT-GUIDE.md) and never counts as an independent external human review.",
            "",
            "## Rehearsal Summary (`Steps 1–5`, Zero-Lean Dry Run)",
            "",
            "| Step | Outcome | Key Verified Evidence |",
            "|---|---|---|",
            f"| {s1['step']} | `{'PASS' if s1['passed'] else 'FAIL'}` | UTC `{s1['utc']}`, `{s1['closure_modules']}` closure / `{s1['core_modules']}` core / `{s1['declarations']:,}` decls / `{s1['theorems']:,}` thms / `{s1['authored_axioms']}` authored axioms (`{s1['generated_axiom_entries']}` `{s1['generated_axioms']}` helpers separated) |",
            f"| {s2['step']} | `{'PASS' if s2['passed'] else 'FAIL'}` | `SeamLoop.lean` lines `{s2['seam_anchors']}`; `check_periphery.py --check-stale` `{s2['periphery_total']}/{s2['periphery_active']}` active (`stale={s2['stale_count']}`, `tampers_owed={s2['tampers_owed']}`) |",
            f"| {s3['step']} | `{'PASS' if s3['passed'] else 'FAIL'}` | `coarse_handoff={s3['coarse_handoff_verdict']}`, `performative={s3['performative_facade_verdict']}`, `guarded={s3['guarded_open_checks_passed']}/{s3['guarded_open_checks_total']}`, `audit-demo` (`{s3['audit_demo_count']}` certs all `NEVER_CERTIFIED_BY_FINITE_LOGS`), live unit check `{s3['live_runtime_unit_tests_executed']}` OK (AST `{s3['ast_core_unit_tests']} + {s3['ast_e2e_tests']} = {s3['ast_total_tests']}`; full `e2e_prc` runs in `--lake` + built-WASM environment) |",
            f"| {s4['step']} | `{'PASS' if s4['passed'] else 'FAIL'}` | `UE31b` (`0.83`), `MQ3` (`113` stocks), `B4` `FAIL_correlated_pool_drift`, `B5` (`4/11` + `M9_random_veto_matched_rate`), Real-Learner (`chosen_m = null`, `online_passed = false`, `51/54` relapse) all present verbatim |",
            f"| {s5['step']} | `{'PASS' if s5['passed'] else 'FAIL'}` | `scopeLaw_not_entails` + `seamLoop_metaethical_firewall` + `NEVER_CERTIFIED_BY_FINITE_LOGS` + `0` external human reviews preserved cleanly |",
            "",
            f"- **Front & Link Audit Cross-Check:** `links_broken = {len(audit_res['links']['broken_links'])}`, `rule2_passed = {audit_res['rule2_honesty']['passed']}`.",
            "- **Next External Obligation:** Distribute [`EXTERNAL-COLD-READ-INVITATION.zh.md`](../../theories/becoming/review/EXTERNAL-COLD-READ-INVITATION.zh.md) / [`EXTERNAL-COLD-READ-INVITATION.md`](../../theories/becoming/review/EXTERNAL-COLD-READ-INVITATION.md) to independent reviewers after push.",
            "",
        ]
        (output_dir / "HUMAN-AUDIT-REHEARSAL-REPORT.md").write_text("\n".join(lines), encoding="utf-8")

    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Non-Lean Dry-Run Rehearsal for HUMAN-AUDIT-GUIDE")
    parser.add_argument("--check-only", action="store_true", help="Do not write HUMAN-AUDIT-REHEARSAL-REPORT.md")
    args = parser.parse_args(argv)
    res = run_rehearsal(REPO_ROOT, output_dir=AUDIT_DIR, write_report=not args.check_only)
    print(json.dumps(res, indent=2, ensure_ascii=False))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
