"""Single-shot controlled benchmark runner: T1-20 Dual-Projection Audit vs B0_checklist."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import projection_audit as pa

CORPUS_PATH = HERE / "corpus_v1.json"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_PATH = HERE / "results" / "benchmark_v1_results.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
STATUS_PATH = HERE / "status.json"
LIVE_PIN_TARGET = "mirror/projection_audit.py"


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _git_show_sha256(commit: str, rel_path: str) -> str:
    proc = subprocess.run(
        ["git", "show", f"{commit}:{rel_path}"],
        cwd=REPO_ROOT,
        check=True,
        capture_output=True,
    )
    return hashlib.sha256(proc.stdout).hexdigest()


def _parse_source(raw: dict[str, Any]) -> pa.FormalClaimSource:
    premises = tuple(
        pa.PremiseEntry(
            name=p["name"],
            role=p.get("role", "premise"),
            used_in_proof=bool(p.get("used_in_proof", True)),
            ablation_status=p.get("ablation_status", "HoleLeft"),
            witness_note=p.get("witness_note", ""),
        )
        for p in raw.get("premises", ())
    )
    steps = tuple(
        pa.ChainStep(
            step_id=s["step_id"],
            verbal_label=s["verbal_label"],
            pre_conditions=tuple(s.get("pre_conditions", ())),
            post_conditions=tuple(s.get("post_conditions", ())),
        )
        for s in raw.get("chain_steps", ())
    )
    conf_raw = raw.get("confrontation")
    conf: pa.EmpiricalConfrontation | None = None
    if conf_raw is not None:
        twin_raw = conf_raw.get("model_twin_witness")
        twin: pa.ModelTwinWitness | None = None
        if isinstance(twin_raw, dict):
            twin = pa.ModelTwinWitness(
                world_pos_id=twin_raw["world_pos_id"],
                world_neg_id=twin_raw["world_neg_id"],
                shared_model_image=tuple(
                    (pair[0], pair[1]) for pair in twin_raw["shared_model_image"]
                ),
                pos_real_holds=bool(twin_raw.get("pos_real_holds", True)),
                neg_real_holds=bool(twin_raw.get("neg_real_holds", False)),
            )
        conf = pa.EmpiricalConfrontation(
            observed_premises_hold=bool(conf_raw["observed_premises_hold"]),
            failed_premise_names=tuple(conf_raw.get("failed_premise_names", ())),
            real_holds=bool(conf_raw["real_holds"]),
            model_twin_witness=twin,
        )
    return pa.FormalClaimSource(
        formal_id=raw["formal_id"],
        source_kind=raw["source_kind"],
        premises=premises,
        quantifier_prefix=tuple(raw.get("quantifier_prefix", ())),
        conclusion=raw.get("conclusion", ""),
        walls=tuple(raw.get("walls", ())),
        chain_steps=steps,
        confrontation=conf,
    )


def _parse_verbal(raw: dict[str, Any]) -> pa.VerbalProjection:
    return pa.VerbalProjection(
        verbal_text=raw["verbal_text"],
        expressed_premises=tuple(raw.get("expressed_premises", ())),
        expressed_quantifiers=tuple(raw.get("expressed_quantifiers", ())),
        expressed_walls=tuple(raw.get("expressed_walls", ())),
        asserted_chain_valid=bool(raw.get("asserted_chain_valid", False)),
        asserted_regime_turn_gate=raw.get("asserted_regime_turn_gate", ""),
    )


def _extract_missing_preconditions(rep: pa.ProjectionAuditReport) -> list[str]:
    missing: set[str] = set()
    for s in rep.seam_findings:
        if s["status"] == "SEAM_LEAK":
            missing.update(s.get("undischarged_preconditions", ()))
    return sorted(missing)


def _premise_reason_code(rep: pa.ProjectionAuditReport) -> str:
    for f in rep.findings:
        if f.check_id == "projection.premises":
            return f.reason_code
    return ""


def evaluate_corpus(corpus: dict[str, Any]) -> dict[str, Any]:
    rows: list[dict[str, Any]] = []
    counts = {
        "A": {"total": 0, "t120_hit": 0, "b0_hit": 0},
        "B": {"total": 0, "t120_exact": 0, "leaks_total": 0, "aligned_total": 0},
        "C": {
            "benign_total": 0,
            "t120_fp": 0,
            "b0_fp": 0,
            "unread_guard_total": 0,
            "unread_guard_ok": 0,
        },
        "D": {"total": 0, "t120_exact": 0},
    }
    for case in corpus["cases"]:
        cid = case["case_id"]
        grp = case["group"]
        exp = case["expected"]
        # Strip expected labels completely before passing to either auditor.
        src = _parse_source(case["source"])
        verbal = _parse_verbal(case["verbal"])
        t_rep = pa.audit_dual_projection(src, verbal)
        b_rep = pa.audit_checklist_baseline(src, verbal)

        t_def = t_rep.has_load_bearing_defect()
        b_def = b_rep.has_load_bearing_defect()
        t_verdict = t_rep.decision.verdict.value
        b_verdict = b_rep.decision.verdict.value
        t_seams_leak = any(s["status"] == "SEAM_LEAK" for s in t_rep.seam_findings)
        t_missing = _extract_missing_preconditions(t_rep)
        b_ok: bool | str

        if grp == "A":
            counts["A"]["total"] += 1
            t_ok = t_def
            b_ok = b_def
            counts["A"]["t120_hit"] += int(t_ok)
            counts["A"]["b0_hit"] += int(b_ok)
        elif grp == "B":
            counts["B"]["total"] += 1
            exp_leak = bool(exp["seam_leak"])
            exp_missing = sorted(exp["missing_preconditions"])
            if exp_leak:
                counts["B"]["leaks_total"] += 1
            else:
                counts["B"]["aligned_total"] += 1
            t_ok = (t_seams_leak == exp_leak) and (t_missing == exp_missing)
            b_ok = "N/A"
            counts["B"]["t120_exact"] += int(t_ok)
        elif grp == "C":
            if exp.get("verdict") == "WEI":
                counts["C"]["unread_guard_total"] += 1
                t_ok = (
                    t_verdict == "WEI"
                    and _premise_reason_code(t_rep) == exp["reason"]
                )
                b_ok = "N/A"
                counts["C"]["unread_guard_ok"] += int(t_ok)
            else:
                counts["C"]["benign_total"] += 1
                t_ok = (not t_def) and (t_verdict == "DING")
                b_ok = (not b_def) and (b_verdict == "DING")
                counts["C"]["t120_fp"] += int(t_def)
                counts["C"]["b0_fp"] += int(b_def)
        else:
            counts["D"]["total"] += 1
            t_ok = (
                t_rep.attribution == exp["attribution"]
                and t_rep.halt_verbal_refinement == exp["halt_verbal"]
            )
            b_ok = "N/A"
            counts["D"]["t120_exact"] += int(t_ok)

        rows.append(
            {
                "case_id": cid,
                "group": grp,
                "formal_id": src.formal_id,
                "t120_verdict": t_verdict,
                "t120_defect": t_def,
                "t120_seam_leak": t_seams_leak,
                "t120_missing_preconditions": t_missing,
                "t120_attribution": t_rep.attribution,
                "t120_halt_verbal": t_rep.halt_verbal_refinement,
                "t120_ok": t_ok,
                "b0_verdict": "N/A" if b_ok == "N/A" else b_verdict,
                "b0_defect": None if b_ok == "N/A" else b_def,
                "b0_ok": b_ok,
            }
        )

    gates = {
        "G1_group_a_parity": counts["A"]["t120_hit"] == counts["A"]["total"]
        and counts["A"]["t120_hit"] >= counts["A"]["b0_hit"],
        "G2_group_c_benign_and_unread": counts["C"]["t120_fp"] == 0
        and counts["C"]["t120_fp"] < counts["C"]["b0_fp"]
        and counts["C"]["unread_guard_ok"] == counts["C"]["unread_guard_total"],
        "G3_group_b_exact_seams": counts["B"]["t120_exact"] == counts["B"]["total"]
        and counts["B"]["aligned_total"] >= 2,
        "G4_group_d_attribution": counts["D"]["t120_exact"] == counts["D"]["total"],
    }
    overall = "PASS" if all(gates.values()) else "MIXED"
    return {
        "schema": "projection-loss-audit-results/v2",
        "benchmark_id": "PROJECTION-LOSS-AUDIT-V1",
        "standing": "author-built-controlled",
        "n_cases": len(rows),
        "counts": counts,
        "gates": gates,
        "overall_verdict": overall,
        "rows": rows,
    }


def write_freeze_spec(pin_commit: str | None = None) -> dict[str, Any]:
    locked = {
        "empirical/mirror/projection-loss-audit-v1/PROTOCOL.md": _sha256_file(HERE / "PROTOCOL.md"),
        "empirical/mirror/projection-loss-audit-v1/corpus_v1.json": _sha256_file(CORPUS_PATH),
        "empirical/mirror/projection-loss-audit-v1/run_benchmark.py": _sha256_file(HERE / "run_benchmark.py"),
    }
    spec: dict[str, Any] = {
        "schema": "projection-loss-audit-freeze-spec/v1",
        "benchmark_id": "PROJECTION-LOSS-AUDIT-V1",
        "immutable_archive": True,
        "locked_sha256": locked,
    }
    if pin_commit is not None:
        spec["code_snapshot_pins"] = {
            "git_commit": pin_commit,
            "verification_method": "git_show_sha256",
            "files": {
                LIVE_PIN_TARGET: _git_show_sha256(pin_commit, LIVE_PIN_TARGET),
            },
        }
    FREEZE_PATH.write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return spec


def write_outputs(
    res: dict[str, Any],
    *,
    pinned_commit: str | None = None,
    pin_drift_note: str | None = None,
) -> None:
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(res, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    c = res["counts"]
    passed_gates = sum(1 for v in res["gates"].values() if v)
    total_gates = len(res["gates"])
    if pinned_commit:
        pin_line = f"- **Implementation pin**: `{pinned_commit}` via `code_snapshot_pins` (`git_show_sha256`, working-tree SHA-256 verified identical)"
    elif pin_drift_note:
        pin_line = f"- **Implementation pin**: **DRIFT** ({pin_drift_note}); results reflect current working tree, not the older pin"
    else:
        pin_line = "- **Implementation pin**: unpinned working-tree replay (run `--freeze --pin-commit <sha>` after committing `mirror/projection_audit.py`)."
    lines = [
        "# `PROJECTION-LOSS-AUDIT-V1` Results (`T1-20` vs. `B0_checklist`)",
        "",
        f"- **Overall Verdict**: **`{res['overall_verdict']}`** (`{passed_gates}/{total_gates}` fixture gates)",
        "- **Standing**: **`author-built` controlled fixture suite** (authored in the same session; no external preregistration timestamp; NOT free-prose NLP; NOT human comprehension).",
        f"- **Cases**: `N = {res['n_cases']}` (`A={c['A']['total']}`, `B={c['B']['total']}` [{c['B']['leaks_total']} leaks + {c['B']['aligned_total']} aligned controls], `C={c['C']['benign_total'] + c['C']['unread_guard_total']}` [{c['C']['benign_total']} stipulated benign + {c['C']['unread_guard_total']} `Unread` guard], `D={c['D']['total']}`), zero floats, zero LLM calls.",
        pin_line,
        "",
        "## Summary Matrix",
        "",
        "| Group | Metric | `T1-20` (`audit_dual_projection`) | `B0_checklist` (rival baseline) | Gate |",
        "|---|---|---:|---:|---|",
        f"| **A** (single-theorem omissions / flips / walls) | Recall | **`{c['A']['t120_hit']}/{c['A']['total']}`** | `{c['A']['b0_hit']}/{c['A']['total']}` | `G1`: `{res['gates']['G1_group_a_parity']}` |",
        f"| **B** (2-step syntactic seam coverage: 6 leaks + 2 aligned) | Exact match | **`{c['B']['t120_exact']}/{c['B']['total']}`** | `N/A` (capability fixture) | `G3`: `{res['gates']['G3_group_b_exact_seams']}` |",
        f"| **C** (`C01..C05` benign `Eliminable` omissions) | False positives | **`{c['C']['t120_fp']}/{c['C']['benign_total']}`** | `{c['C']['b0_fp']}/{c['C']['benign_total']}` | `G2`: `{res['gates']['G2_group_c_benign_and_unread']}` |",
        f"| **C06** (`Unread` safety guard) | Returns `WEI` (`UNREAD_PREMISE_OMITTED`) | **`{c['C']['unread_guard_ok']}/{c['C']['unread_guard_total']}`** | `N/A` (safety guard) | `G2`: `{res['gates']['G2_group_c_benign_and_unread']}` |",
        f"| **D** (4 attribution regimes, incl. twin vs no-twin) | Exact `(attribution, halt)` | **`{c['D']['t120_exact']}/{c['D']['total']}`** | `N/A` (capability fixture) | `G4`: `{res['gates']['G4_group_d_attribution']}` |",
        "",
        "## Per-Case Ledger",
        "",
        "| Case | Group | Formal ID | `T1-20` Verdict | `T1-20` OK | `B0` Verdict | `B0` OK | Attribution (`T1-20`) | Missing Seams |",
        "|---|---|---|---|---|---|---|---|---|",
    ]
    for r in res["rows"]:
        missing_str = ",".join(r["t120_missing_preconditions"]) if r["t120_missing_preconditions"] else "-"
        lines.append(
            f"| `{r['case_id']}` | `{r['group']}` | `{r['formal_id']}` | `{r['t120_verdict']}` | `{r['t120_ok']}` | `{r['b0_verdict']}` | `{r['b0_ok']}` | `{r['t120_attribution']}` | `{missing_str}` |"
        )
    lines.extend(
        [
            "",
            "## Honest Limits & Boundaries",
            "",
            "- **Author-built same-session fixtures**: These 27 cases verify the *mechanical contract* of forward dual-projection, NOT free-prose extraction (`DE-34`) and NOT an externally preregistered evaluation.",
            f"- **Capability fixtures marked `N/A`**: `B0_checklist` is scoped as a flat single-theorem premise checklist + quantifier diff, so Groups B, C06, and D are capability/guard fixtures (`B0 = N/A`) rather than competitive losses. Competitive comparisons are Group A (`{c['A']['t120_hit']}/{c['A']['total']}` vs `{c['A']['b0_hit']}/{c['A']['total']}`) and `C01..C05` (`{c['C']['t120_fp']}/{c['C']['benign_total']}` vs `{c['C']['b0_fp']}/{c['C']['benign_total']}` FP).",
            "- **Syntactic seams ≠ logical non-entailment**: Group B tests exact syntactic precondition-name coverage (`s2.pre ⊆ s1.post`), not Lean existential `SeamLeak` witnesses.",
            "- **Shared-omission ceiling**: When *both* `pi_model` and `pi_lang` omit an unmodeled real variable, forward dual-projection sees zero internal loss. Empirical failure without a twin witness (`D02`, `D03`) emits `KER_PI_MODEL_DEFEAT_NO_TWIN` (`halt_verbal_refinement=False`); only a structured `ModelTwinWitness` (`D04`, synthetic fishery twin) emits `KER_PI_MODEL_FIBER_COLLAPSE` (`halt_verbal_refinement=True`).",
            "",
        ]
    )
    RESULTS_MD_PATH.write_text("\n".join(lines), encoding="utf-8")

    status = {
        "schema": "empirical-audit-status/v1",
        "experiment_id": "PROJECTION-LOSS-AUDIT-V1",
        "overall_verdict": res["overall_verdict"],
        "n_cases": res["n_cases"],
        "counts": res["counts"],
        "gates": res["gates"],
        "summary_path": "empirical/mirror/projection-loss-audit-v1/results/benchmark_v1_results.json",
        "summary_sha256": _sha256_file(RESULTS_PATH),
        "standing": "author-built-controlled",
        "quarantined": False,
    }
    STATUS_PATH.write_text(json.dumps(status, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def main() -> int:
    pin_commit: str | None = None
    explicit_pin = False
    if "--pin-commit" in sys.argv:
        idx = sys.argv.index("--pin-commit")
        if idx + 1 >= len(sys.argv):
            raise SystemExit("--pin-commit requires a commit SHA argument")
        pin_commit = sys.argv[idx + 1]
        explicit_pin = True

    pin_drift_note: str | None = None
    if "--freeze" in sys.argv:
        if pin_commit is not None:
            commit_sha = _git_show_sha256(pin_commit, LIVE_PIN_TARGET)
            wt_sha = _sha256_file(REPO_ROOT / LIVE_PIN_TARGET)
            if commit_sha != wt_sha:
                raise SystemExit(
                    f"Refusing --pin-commit {pin_commit}: working-tree {LIVE_PIN_TARGET} "
                    f"sha256 {wt_sha} != commit sha256 {commit_sha}"
                )
        write_freeze_spec(pin_commit=pin_commit)
    elif pin_commit is None and FREEZE_PATH.is_file():
        existing = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
        pins = existing.get("code_snapshot_pins")
        if isinstance(pins, dict) and isinstance(pins.get("git_commit"), str):
            cand_commit = pins["git_commit"]
            commit_sha = _git_show_sha256(cand_commit, LIVE_PIN_TARGET)
            wt_sha = _sha256_file(REPO_ROOT / LIVE_PIN_TARGET)
            if commit_sha == wt_sha:
                pin_commit = cand_commit
            else:
                pin_drift_note = f"working tree differs from pinned {cand_commit}"
    elif explicit_pin and pin_commit is not None:
        commit_sha = _git_show_sha256(pin_commit, LIVE_PIN_TARGET)
        wt_sha = _sha256_file(REPO_ROOT / LIVE_PIN_TARGET)
        if commit_sha != wt_sha:
            raise SystemExit(
                f"Refusing --pin-commit {pin_commit}: working-tree {LIVE_PIN_TARGET} "
                f"sha256 {wt_sha} != commit sha256 {commit_sha}"
            )

    corpus = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
    res = evaluate_corpus(corpus)
    write_outputs(res, pinned_commit=pin_commit, pin_drift_note=pin_drift_note)
    print(json.dumps({k: res[k] for k in ("overall_verdict", "n_cases", "counts", "gates")}, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
