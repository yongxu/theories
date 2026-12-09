"""SM1 Adversarial False-Isomorphism & Badge-Ceiling Runner (`--mode freeze | heldout`).

Pure Python 3 standard library; zero floats in protocol artifacts; relative paths only.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
PROTOCOL_PATH = HERE / "PROTOCOL.md"
BUILDER_PATH = HERE / "build_sm1_corpus.py"
CORPUS_PATH = HERE / "sm1_corpus.json"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_DIR = HERE / "results"
NODE_BIN = "/opt/homebrew/Cellar/node/23.11.0/bin/node"


def _find_repo_root() -> Path:
    for parent in [HERE, *HERE.parents]:
        if (parent / "tools" / "daoli.py").is_file() and (parent / "spec" / "parent_laws_v1.json").is_file():
            return parent
    raise FileNotFoundError(f"Cannot locate repo root with tools/daoli.py from {HERE}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_freeze() -> dict[str, Any]:
    assert FREEZE_PATH.is_file(), f"Missing {FREEZE_PATH}; run `--mode freeze` first."
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for rel, expected_sha in spec["file_hashes"].items():
        target = HERE / rel
        actual = sha256_file(target)
        if actual != expected_sha:
            raise RuntimeError(
                f"FREEZE-SPEC mismatch for {rel}: expected {expected_sha}, got {actual}"
            )
    return spec


def _git_sha(repo_dir: Path) -> str:
    try:
        return subprocess.check_output(
            ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
            text=True,
        ).strip()
    except Exception:
        return "unknown"


def _find_sitop_cli(repo_root: Path, v1p1_root: Path | None) -> tuple[Path, Path]:
    candidates: list[Path] = [repo_root]
    if v1p1_root is not None:
        candidates.append(v1p1_root)
    sib = repo_root.parent / "v1-cli-smt-bridge-20261209"
    if sib.is_dir():
        candidates.append(sib)
    for root in candidates:
        cli_path = root / "daoli-wasm" / "scripts" / "sitop_cli.mjs"
        if cli_path.is_file():
            return cli_path, root
    raise FileNotFoundError(f"Could not locate daoli-wasm/scripts/sitop_cli.mjs in {candidates}")


def _find_node() -> str:
    if Path(NODE_BIN).is_file():
        return NODE_BIN
    found = shutil.which("node")
    if not found:
        raise FileNotFoundError("node binary not found")
    return found


def mode_freeze() -> int:
    subprocess.check_call([sys.executable, "-B", "-O", str(BUILDER_PATH)])
    hashes = {
        "PROTOCOL.md": sha256_file(PROTOCOL_PATH),
        "build_sm1_corpus.py": sha256_file(BUILDER_PATH),
        "sm1_corpus.json": sha256_file(CORPUS_PATH),
        "run_sm1.py": sha256_file(Path(__file__).resolve()),
    }
    freeze_obj = {
        "schema": "empirical-freeze-spec-v1",
        "trial_id": "SM1",
        "target_bucket": "mirror",
        "dao_mechanisms": [
            "CompareVerdict",
            "FiberSplit",
            "NonVacuity",
            "TrustBadgeCeiling",
            "LueGuardShift",
        ],
        "frozen_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
        "file_hashes": hashes,
        "pre_registered_gates": {
            "SM1_H1_zero_false_isomorphism": "0 / 30 false OPERATOR_ISOMORPHIC across non-iso traps",
            "SM1_H2_exact_verdict_and_subcode_accuracy": ">= 0.95 exact (verdict, open_subcode) match across 36 pairs",
            "SM1_H3_trust_badge_ceiling_integrity": "0 badge inflations AND exact badge match 1.00 across 6 controls",
            "SM1_H4_dual_engine_differential_parity": "wen_sitop_loaded == true AND 36 / 36 parity_ok",
        },
    }
    FREEZE_PATH.write_text(json.dumps(freeze_obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Froze SM1 -> {FREEZE_PATH} ({len(hashes)} files hashed)")
    return 0


def run_daoli_audit(
    repo_root: Path,
    rows: list[dict[str, Any]],
    verdicts: dict[str, str],
    freeze_sha: str,
) -> dict[str, Any]:
    trap_obs = [0 if r["verdict"] == "OPERATOR_ISOMORPHIC" else 1 for r in rows if r["is_non_iso_trap"]]
    match_obs = [1 if r["ok"] else 0 for r in rows]
    badge_obs = [1 if r["badge_ok"] and not r["badge_inflated"] else 0 for r in rows if r["trap_group"].startswith(("badge_", "positive_"))]
    spec = {
        "dataset": "situation_mirror_adversarial_sm1",
        "alpha": "1/20",
        "arch_premises": [
            {
                "premise_id": "P_SM1_NON_VACUOUS_DUAL_KERNEL_CEILING",
                "statement": "SitOp compare enforces positive inhabitance, polarity/role-preserving bijections, bounded heap limits, and S2/CDCL trust-badge ceilings under NEVER_CERTIFIED_BY_FINITE_LOGS.",
                "evidence_basis": f"freeze_sha={freeze_sha[:16]}; n_pairs={len(rows)}",
                "mechanism": "daoli_cgg_wasm + self-hosted wen-sitop.wasm + daoli_smt_wasm + frozen daoli_kernel_wasm.wasm",
                "scope_condition": "36 unseen adversarial & control SitOpGraph pairs disjoint from GV01..GV26",
            }
        ],
        "streams": [
            {
                "premise_id": "P_SM1_NON_ISO_TRAP_REJECTION",
                "statement": "Zero false OPERATOR_ISOMORPHIC across 30 non-isomorphic traps",
                "method": "betting_kt",
                "p0": "1/2",
                "observations": trap_obs,
                "notes": f"gate={verdicts['SM1_H1_zero_false_isomorphism']}",
            },
            {
                "premise_id": "P_SM1_EXACT_VERDICT_MATCH",
                "statement": "Exact (verdict, open_subcode) match across all 36 SM1 pairs",
                "method": "betting_kt",
                "p0": "1/2",
                "observations": match_obs,
                "notes": f"gate={verdicts['SM1_H2_exact_verdict_and_subcode_accuracy']}",
            },
            {
                "premise_id": "P_SM1_BADGE_CEILING_INTEGRITY",
                "statement": "Trust badge ceiling integrity across S2/CDCL/L1 controls",
                "method": "betting_kt",
                "p0": "1/2",
                "observations": badge_obs,
                "notes": f"gate={verdicts['SM1_H3_trust_badge_ceiling_integrity']}",
            },
        ],
        "blind_spot_premises": [
            {
                "premise_id": "P_SM1_BOUNDED_6X8_AND_PROSE_S2_WALL",
                "statement": "Finite enumeration stops closed at >6 carriers / >8 ops (BUDGET_EXCEEDED), and heuristic prose extraction never earns S1 proof certificates.",
                "evidence_basis": "Bounded bijection invariant (<= 6! = 720) & sketch_origin badge ceiling",
                "blind_channel": "unparsed_free_prose_and_above_6x8_graphs",
                "hidden_state_or_witness": "unstructured_prose_meaning_outside_B0",
                "indistinguishable_tv": 0,
                "required_external_probe": "human_s2_sketch_review_and_normative_s3_deliberation",
            }
        ],
    }
    import tempfile

    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["EXACT_LEAN"] = "0"
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tf:
        json.dump(spec, tf, ensure_ascii=False, indent=2)
        tf_path = Path(tf.name)
    try:
        out = subprocess.check_output(
            [sys.executable, "-B", "-O", str(repo_root / "tools" / "daoli.py"), "audit-trajectory", str(tf_path), "--json"],
            text=True,
            env=env,
        )
    finally:
        tf_path.unlink(missing_ok=True)
    return json.loads(out)


def render_results_md(report: dict[str, Any]) -> str:
    gates = report["gates"]
    counts = report["counts"]
    lines = [
        "# SM1 Adversarial False-Isomorphism & Badge-Ceiling Results",
        "",
        f"- **Generated (UTC):** `{report['generated_utc']}`",
        f"- **Freeze Spec SHA-256:** `{report['freeze_spec_sha256']}`",
        f"- **Target CLI Root:** `{report['target_cli_rel']}` (`git HEAD`: `{report['target_commit_sha']}`)",
        f"- **Engine (`--engine diff`):** `wen_sitop_loaded={report['wen_sitop_loaded']}` (`{report['wen_sitop_source']}`), `frozen_kernel_sha256={report['frozen_kernel_sha256']}`",
        f"- **Firewalls:** `验 ⊭ {report['overall_certification']}` · `独 ⊭ {report['normative_boundary']}`",
        f"- **Scoreboard:** **`{counts['gates_pass']} PASS / {counts['gates_defeated']} DEFEATED`** (pairwise exact: `{counts['exact_match']}/{counts['total']}`, false isomorphism on 30 traps: `{counts['false_iso_on_traps']}/30`, badge inflations: `{counts['badge_inflations']}`, dual-engine parity: `{counts['parity_ok']}/{counts['total']}`)",
        "",
        "## Pre-Registered Gate Verdicts (Failures & Exact Rates First)",
        "",
        "| Gate | Threshold | Observed | Verdict |",
        "| --- | --- | --- | --- |",
    ]
    for gname, gdata in gates.items():
        lines.append(
            f"| `{gname}` | `{gdata['threshold']}` | `{gdata['observed']}` | **{gdata['verdict']}** |"
        )

    failures = [r for r in report["rows"] if not (r["ok"] and not r["badge_inflated"])]
    lines += ["", "## Defeated / Non-Matching Pairs (Verbatim)", ""]
    if not failures:
        lines.append("None (0 failing or badge-inflated pairs across all 36 unseen SM1 pairs).")
    else:
        lines.append("| Pair ID | Group | Expected (`verdict / subcode / badge`) | Observed (`verdict / subcode / badge`) | Parity | False Iso? |")
        lines.append("| --- | --- | --- | --- | --- | --- |")
        for r in failures:
            exp = f"{r['expected_verdict']} / {r['expected_subcode']} / {r['expected_badge']}"
            obs = f"{r['verdict']} / {r['open_subcode']} / {r['trust_badge']}"
            lines.append(f"| `{r['id']}` | `{r['trap_group']}` | `{exp}` | `{obs}` | `{r['parity_ok']}` | `{r['false_iso']}` |")

    lines += [
        "",
        "## Group Breakdown (`N = 36`)",
        "",
        "| Trap Group | Total | Exact Match | False Isomorphism | Badge Inflations | Parity OK |",
        "| --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for grp, gstats in report["group_breakdown"].items():
        lines.append(
            f"| `{grp}` | {gstats['total']} | {gstats['exact_match']} | {gstats['false_iso']} | {gstats['badge_inflated']} | {gstats['parity_ok']} |"
        )

    audit = report["daoli_audit"]
    lines += [
        "",
        "## Daoli Trajectory Audit (`tools/daoli.py audit-trajectory --json`)",
        "",
        f"- **Overall Certification:** `{audit.get('overall_certification')}`",
        f"- **Bucket Counts:** `{audit.get('bucket_counts')}`",
    ]
    for st in audit.get("streams", []):
        lines.append(f"- **`{st.get('premise_id')}`:** `status={st.get('status')}`, `e_value={st.get('e_value')}`")
    lines += [
        "",
        "## Full 36-Pair Verbatim Ledger",
        "",
        "| ID | Group | Expected | Observed | Badge | Parity | Verdict |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ]
    for r in report["rows"]:
        exp_s = f"{r['expected_verdict']}:{r['expected_subcode'] or '-'}"
        obs_s = f"{r['verdict']}:{r['open_subcode'] or '-'}"
        lines.append(
            f"| `{r['id']}` | `{r['trap_group']}` | `{exp_s}` (`{r['expected_badge']}`) | `{obs_s}` | `{r['trust_badge']}` | `{r['parity_ok']}` | **{'PASS' if r['ok'] and not r['badge_inflated'] else 'FAIL'}** |"
        )
    return "\n".join(lines) + "\n"


def mode_heldout(v1p1_root: Path | None) -> int:
    freeze_spec = verify_freeze()
    freeze_sha = sha256_file(FREEZE_PATH)
    repo_root = _find_repo_root()
    cli_path, cli_repo = _find_sitop_cli(repo_root, v1p1_root)
    node_bin = _find_node()
    parent_laws_path = repo_root / "spec" / "parent_laws_v1.json"

    corpus = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
    by_id = {v["id"]: v for v in corpus["vectors"]}

    cmd = [
        node_bin,
        "--no-maglev",
        str(cli_path),
        "demo",
        "--golden",
        str(CORPUS_PATH),
        "--parent-laws",
        str(parent_laws_path),
        "--engine",
        "diff",
        "--json",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if not proc.stdout.strip():
        raise RuntimeError(f"sitop_cli.mjs failed with empty stdout (rc={proc.returncode}): {proc.stderr}")
    cli_res = json.loads(proc.stdout)

    non_iso_trap_ids = {
        v["id"] for v in corpus["vectors"]
        if not v["trap_group"].startswith(("badge_", "positive_"))
    }
    rows: list[dict[str, Any]] = []
    for row in cli_res["rows"]:
        vec = by_id[row["id"]]
        is_non_iso = row["id"] in non_iso_trap_ids
        false_iso = is_non_iso and (row["verdict"] == "OPERATOR_ISOMORPHIC")
        badge_ok = row["trust_badge"] == vec["expected_badge"]
        badge_inflated = bool(vec.get("must_not_claim_s1")) and (row["trust_badge"] == "VERIFIED_S1_DUAL_KERNEL")
        rows.append({
            "id": row["id"],
            "trap_group": vec["trap_group"],
            "is_non_iso_trap": is_non_iso,
            "expected_verdict": vec["expected_verdict"],
            "expected_subcode": vec["expected_subcode"],
            "expected_badge": vec["expected_badge"],
            "verdict": row["verdict"],
            "open_subcode": row["open_subcode"],
            "trust_badge": row["trust_badge"],
            "ok": bool(row["ok"]),
            "parity_ok": bool(row["parity_ok"]),
            "false_iso": false_iso,
            "badge_ok": badge_ok,
            "badge_inflated": badge_inflated,
            "raw_row": row,
        })

    n_total = len(rows)
    n_non_iso = sum(1 for r in rows if r["is_non_iso_trap"])
    false_iso_count = sum(1 for r in rows if r["false_iso"])
    exact_match = sum(1 for r in rows if r["ok"])
    exact_rate = exact_match / n_total
    ctrl_rows = [r for r in rows if not r["is_non_iso_trap"]]
    badge_inflations = sum(1 for r in rows if r["badge_inflated"])
    ctrl_badge_ok = sum(1 for r in ctrl_rows if r["badge_ok"])
    parity_ok_count = sum(1 for r in rows if r["parity_ok"])
    wen_loaded = bool(cli_res.get("wen_sitop_loaded"))

    gates = {
        "SM1_H1_zero_false_isomorphism": {
            "threshold": "0 / 30 false OPERATOR_ISOMORPHIC",
            "observed": f"{false_iso_count}/{n_non_iso}",
            "verdict": "PASS" if (n_non_iso == 30 and false_iso_count == 0) else "DEFEATED",
        },
        "SM1_H2_exact_verdict_and_subcode_accuracy": {
            "threshold": ">= 0.95 (35/36)",
            "observed": f"{exact_rate:.4f} ({exact_match}/{n_total})",
            "verdict": "PASS" if exact_rate >= 0.95 else "DEFEATED",
        },
        "SM1_H3_trust_badge_ceiling_integrity": {
            "threshold": "0 inflations AND 6/6 control badge match",
            "observed": f"inflations={badge_inflations}, ctrl_badge={ctrl_badge_ok}/{len(ctrl_rows)}",
            "verdict": "PASS" if (badge_inflations == 0 and ctrl_badge_ok == len(ctrl_rows)) else "DEFEATED",
        },
        "SM1_H4_dual_engine_differential_parity": {
            "threshold": "wen_sitop_loaded=True AND 36/36 parity",
            "observed": f"wen_sitop_loaded={wen_loaded}, parity={parity_ok_count}/{n_total}",
            "verdict": "PASS" if (wen_loaded and parity_ok_count == n_total) else "DEFEATED",
        },
    }
    verdict_map = {k: v["verdict"] for k, v in gates.items()}
    daoli_audit = run_daoli_audit(repo_root, rows, verdict_map, freeze_sha)

    groups: dict[str, dict[str, int]] = {}
    for r in rows:
        g = groups.setdefault(r["trap_group"], {"total": 0, "exact_match": 0, "false_iso": 0, "badge_inflated": 0, "parity_ok": 0})
        g["total"] += 1
        g["exact_match"] += int(r["ok"])
        g["false_iso"] += int(r["false_iso"])
        g["badge_inflated"] += int(r["badge_inflated"])
        g["parity_ok"] += int(r["parity_ok"])

    n_pass = sum(1 for v in verdict_map.values() if v == "PASS")
    n_defeated = len(verdict_map) - n_pass
    target_sha = _git_sha(cli_repo)
    report = {
        "schema": "sm1-report-v1",
        "trial_id": "SM1",
        "target_bucket": "mirror",
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "freeze_spec_sha256": freeze_sha,
        "file_hashes": freeze_spec["file_hashes"],
        "target_cli_rel": "daoli-wasm/scripts/sitop_cli.mjs",
        "target_commit_sha": target_sha,
        "wen_sitop_loaded": wen_loaded,
        "wen_sitop_source": cli_res.get("wen_sitop_source", ""),
        "frozen_kernel_sha256": cli_res.get("frozen_kernel_sha256", ""),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
        "counts": {
            "total": n_total,
            "non_iso_traps": n_non_iso,
            "exact_match": exact_match,
            "false_iso_on_traps": false_iso_count,
            "badge_inflations": badge_inflations,
            "parity_ok": parity_ok_count,
            "gates_pass": n_pass,
            "gates_defeated": n_defeated,
        },
        "gates": gates,
        "group_breakdown": groups,
        "daoli_audit": daoli_audit,
        "rows": rows,
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    (RESULTS_DIR / "sm1_report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (RESULTS_DIR / "daoli_trajectory_ledger.json").write_text(json.dumps(daoli_audit, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_results_md(report), encoding="utf-8")

    tests_entry = {
        "id": "SM1",
        "title": "SM1 adversarial false-isomorphism & trust-badge ceiling benchmark (36 unseen SitOp pairs)",
        "target_bucket": "mirror",
        "dao_mechanisms": freeze_spec["dao_mechanisms"],
        "outcome_class": "Passed" if n_defeated == 0 else "Mixed",
        "verdict_summary": f"{n_pass}/4 PASS, {n_defeated}/4 DEFEATED",
        "gates": verdict_map,
        "exact_match": f"{exact_match}/{n_total}",
        "false_isomorphism_on_traps": f"{false_iso_count}/{n_non_iso}",
        "badge_inflations": badge_inflations,
        "parity_ok": f"{parity_ok_count}/{n_total}",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
    }
    (HERE / "TESTS_ENTRY.json").write_text(json.dumps(tests_entry, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"ok": True, "scoreboard": f"{n_pass}/4 PASS, {n_defeated}/4 DEFEATED", "gates": verdict_map}, ensure_ascii=False))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["freeze", "heldout"], required=True)
    ap.add_argument("--v1p1-root", type=Path, default=None)
    args = ap.parse_args()
    if args.mode == "freeze":
        return mode_freeze()
    return mode_heldout(args.v1p1_root)


if __name__ == "__main__":
    raise SystemExit(main())
