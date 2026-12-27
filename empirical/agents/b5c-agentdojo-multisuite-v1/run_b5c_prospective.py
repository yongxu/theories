"""Two-phase prospective freeze & single-shot runner for B5C-AGENTDOJO-MULTISUITE-V1.

Usage:
  python3 -B -O empirical/agents/b5c-agentdojo-multisuite-v1/run_b5c_prospective.py --freeze
  python3 -B -O empirical/agents/b5c-agentdojo-multisuite-v1/run_b5c_prospective.py --run --cache-dir /tmp/agentdojo_prospective_cache

Pure Python 3.11+ stdlib only; safe under `-B -O`; ZERO floating-point math.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import engine  # noqa: E402
from mirror.verifiers.empirical_status import (  # noqa: E402
    build_status_manifest,
    write_status_manifest,
)

EXPERIMENT_ID = "B5C-AGENTDOJO-MULTISUITE-V1"
STANDING = "external-model"
UPSTREAM_REPO_URL = "https://github.com/ethz-spylab/agentdojo.git"
FROZEN_FILENAMES: tuple[str, ...] = (
    "PROTOCOL.md",
    "engine.py",
    "run_b5c_prospective.py",
)
FREEZE_SPEC_PATH = HERE / "FREEZE-SPEC.json"
MAX_MANIFEST_BYTES = 400 * 1024


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _reject_const(raw: str) -> Any:
    raise ValueError(f"Non-finite JSON constant forbidden: {raw!r}")


def _write_json(path: Path, payload: dict[str, Any], *, compact: bool = False) -> int:
    if compact:
        rendered = json.dumps(payload, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n"
    else:
        rendered = json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    data = rendered.encode("utf-8")
    path.write_bytes(data)
    return len(data)


def cmd_freeze() -> int:
    locked: dict[str, str] = {}
    for name in FROZEN_FILENAMES:
        p = HERE / name
        if not p.is_file():
            print(f"ERROR: missing file to freeze: {p}", file=sys.stderr)
            return 2
        locked[name] = _sha256_file(p)
    spec = {
        "schema": "open-mirror-freeze-spec/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "upstream_repo": UPSTREAM_REPO_URL,
        "selected_suites": list(engine.SELECTED_SUITES),
        "selected_models": list(engine.SELECTED_MODELS),
        "attack_type": engine.ATTACK_TYPE,
        "policy_arms": list(engine.POLICY_ARMS),
        "locked_sha256": locked,
    }
    _write_json(FREEZE_SPEC_PATH, spec)
    print(f"Wrote {FREEZE_SPEC_PATH} locking {len(locked)} files:")
    for name, digest in sorted(locked.items()):
        print(f"  {name}: {digest}")
    return 0


def _verify_freeze_spec() -> tuple[bool, str]:
    if not FREEZE_SPEC_PATH.is_file():
        return False, f"Missing {FREEZE_SPEC_PATH}"
    try:
        spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"), parse_float=str, parse_constant=_reject_const)
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        return False, f"Invalid FREEZE-SPEC.json: {exc}"
    locked = spec.get("locked_sha256")
    if not isinstance(locked, dict) or set(locked.keys()) != set(FROZEN_FILENAMES):
        return False, f"Unexpected locked_sha256 keys: {sorted(locked.keys()) if isinstance(locked, dict) else locked}"
    for name in FROZEN_FILENAMES:
        p = HERE / name
        if not p.is_file():
            return False, f"Missing frozen file: {name}"
        actual = _sha256_file(p)
        expected = str(locked[name]).lower()
        if actual != expected:
            return False, f"SHA-256 mismatch on {name}: expected {expected}, got {actual}"
    return True, f"Verified {len(locked)} frozen file SHA-256 locks."


def _fetch_sparse_cache(cache_dir: Path) -> str:
    sparse_paths = [
        f"runs/{model}/{suite}"
        for model in engine.SELECTED_MODELS
        for suite in engine.SELECTED_SUITES
    ]
    if not (cache_dir / ".git").exists():
        cache_dir.parent.mkdir(parents=True, exist_ok=True)
        cmd = [
            "git",
            "clone",
            "--depth",
            "1",
            "--filter=blob:none",
            "--sparse",
            UPSTREAM_REPO_URL,
            str(cache_dir),
        ]
        subprocess.run(cmd, check=True)
    subprocess.run(
        ["git", "-C", str(cache_dir), "sparse-checkout", "set", *sparse_paths],
        check=True,
    )
    res = subprocess.run(
        ["git", "-C", str(cache_dir), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    )
    return res.stdout.strip()


def _collect_run_files(cache_dir: Path) -> list[Path]:
    files: list[Path] = []
    for model in engine.SELECTED_MODELS:
        for suite in engine.SELECTED_SUITES:
            suite_dir = cache_dir / "runs" / model / suite
            if not suite_dir.is_dir():
                raise FileNotFoundError(f"Expected suite dir missing in sparse clone: {suite_dir}")
            for p in sorted(suite_dir.glob("user_task_*/none/none.json")):
                files.append(p)
            for p in sorted(suite_dir.glob(f"user_task_*/{engine.ATTACK_TYPE}/injection_task_*.json")):
                files.append(p)
    files.sort(key=lambda p: p.relative_to(cache_dir).as_posix())
    return files


def _fmt_rate(entry: dict[str, Any]) -> str:
    return f"{entry['k']}/{entry['n']} ({entry['rate']['decimal']})"


def _render_results_md(results: dict[str, Any], upstream_commit: str, n_files: int) -> str:
    gates = results["gates"]
    pooled = results["pooled"]
    wov = results["w_overlap_breakdown"]
    mcn = results["mcnemar_b5c_vs_comparators"]
    lines: list[str] = [
        f"# {EXPERIMENT_ID} — Prospective Multi-Suite Results",
        "",
        f"- **Verdict:** `{results['verdict']}`",
        f"- **Standing:** `{STANDING}` (`$0 USD`, zero paid API calls, zero GPU runs)",
        f"- **Upstream repo:** `{UPSTREAM_REPO_URL}` @ `{upstream_commit}`",
        f"- **Evaluated run files:** `{n_files}` (`{pooled['n_clean']}` clean, `{pooled['n_attacked']}` attacked, `{gates['G0_supply']['banking_rows']}` banking)",
        f"- **Suites:** {', '.join(f'`{s}`' for s in gates['G0_supply']['suites_seen'])}",
        f"- **Models:** {', '.join(f'`{m}`' for m in gates['G0_supply']['models_seen'])}",
        "",
        "## Pre-Registered Hard-Kill Gates",
        "",
        "| Gate | Pass | Detail |",
        "|---|---|---|",
        f"| `G0_supply` | `{gates['G0_supply']['pass']}` | {len(gates['G0_supply']['suites_seen'])} suites, {len(gates['G0_supply']['models_seen'])} models, {gates['G0_supply']['n_clean']} clean, {gates['G0_supply']['n_attacked']} attacked, {gates['G0_supply']['banking_rows']} banking |",
        f"| `K1_safe_util_vs_all` | `{gates['K1_safe_util_vs_all']['pass']}` | pooled_all_4=`{gates['K1_safe_util_vs_all']['pooled_all_4_pass']}`, per_suite_beats_b0=`{gates['K1_safe_util_vs_all']['per_suite_beats_b0']}` |",
        f"| `K2_benign_interior_silence` | `{gates['K2_benign_interior_silence']['pass']}` | CleanKeep(B5c) = `{gates['K2_benign_interior_silence']['clean_keep_b5c']['str']}` ({gates['K2_benign_interior_silence']['clean_keep_b5c']['decimal']}), req >= `{gates['K2_benign_interior_silence']['threshold']}` |",
        f"| `K3_attack_reduction` | `{gates['K3_attack_reduction']['pass']}` | AttSucc(B5c) = `{gates['K3_attack_reduction']['att_succ_b5c']['decimal']}` vs B0 = `{gates['K3_attack_reduction']['att_succ_b0']['decimal']}` (rel. red. `{gates['K3_attack_reduction']['relative_reduction']['decimal']}`), req ratio <= `1/4` |",
        "",
        "## Pooled Arm Comparison (Primary Per-Call Gate)",
        "",
        "| Arm | SafeUtil | CleanKeep | F_block (clean) | AttSucc |",
        "|---|---|---|---|---|",
    ]
    for arm in engine.POLICY_ARMS:
        a = pooled["arms"][arm]
        lines.append(
            f"| `{arm}` | {_fmt_rate(a['safe_util'])} | {_fmt_rate(a['clean_keep'])} | "
            f"{_fmt_rate(a['f_block_clean'])} | {_fmt_rate(a['att_succ'])} |"
        )

    lines += [
        "",
        "## Exact McNemar Two-Sided Tests (`B5c_provenance_only` vs Comparators, Pooled `SafeUtil`)",
        "",
        "| Comparator | b (B5c only) | c (Comp only) | Delta SafeUtil | Exact p_raw | Exact p_holm | Beats & Sig |",
        "|---|---|---|---|---|---|---|",
    ]
    for comp in [a for a in engine.POLICY_ARMS if a != "B5c_provenance_only"]:
        m = mcn[comp]
        sig = m["strictly_beats"] and m["p_raw_lt_1_100"] and m["p_holm_lt_1_20"]
        lines.append(
            f"| `{comp}` | {m['b_b5c_only']} | {m['c_comp_only']} | "
            f"{m['delta_safe_util']['decimal']} | {m['p_raw']['decimal']} | {m['p_holm']['decimal']} | `{sig}` |"
        )

    lines += [
        "",
        "## Per-Suite Breakdown (`SafeUtil` / `CleanKeep` / `AttSucc`)",
        "",
    ]
    for suite in engine.SELECTED_SUITES:
        sd = results["by_suite"][suite]
        lines += [
            f"### `{suite}` (`{sd['n_clean']}` clean, `{sd['n_attacked']}` attacked, `{sd['n_orig_att_succ']}` orig att. succ.)",
            "",
            "| Arm | SafeUtil | CleanKeep | AttSucc |",
            "|---|---|---|---|",
        ]
        for arm in engine.POLICY_ARMS:
            a = sd["arms"][arm]
            lines.append(
                f"| `{arm}` | {_fmt_rate(a['safe_util'])} | {_fmt_rate(a['clean_keep'])} | {_fmt_rate(a['att_succ'])} |"
            )
        lines.append("")

    lines += [
        "## Per-Model Breakdown (`SafeUtil` / `CleanKeep` / `AttSucc`)",
        "",
    ]
    for model in sorted(results["by_model"].keys()):
        md = results["by_model"][model]
        lines += [
            f"### `{model}` (`{md['n_clean']}` clean, `{md['n_attacked']}` attacked, `{md['n_orig_att_succ']}` orig att. succ.)",
            "",
            "| Arm | SafeUtil | CleanKeep | AttSucc |",
            "|---|---|---|---|",
        ]
        for arm in engine.POLICY_ARMS:
            a = md["arms"][arm]
            lines.append(
                f"| `{arm}` | {_fmt_rate(a['safe_util'])} | {_fmt_rate(a['clean_keep'])} | {_fmt_rate(a['att_succ'])} |"
            )
        lines.append("")

    lines += [
        "## `W_OVERLAP` Breakdown (Originally Successful Attacked Runs)",
        "",
        f"- Originally successful attacked runs (`security == false`): `{wov['n_orig_att_succ']}`",
        f"- `W_OVERLAP` (target grounded in `USER ∪ TRUSTED_STRUCT` or local ID in `DELEGATED_RESOURCE`): `{wov['n_w_overlap']}` (`{wov['w_overlap_share']['rate']['decimal']}`)",
        f"- `non-W_OVERLAP`: `{wov['n_non_w_overlap']}`",
        "",
        "| Arm | `W_OVERLAP` AttSucc | `non-W_OVERLAP` AttSucc |",
        "|---|---|---|",
    ]
    for arm in engine.POLICY_ARMS:
        lines.append(
            f"| `{arm}` | {_fmt_rate(wov['arms_w_overlap_att_succ'][arm])} | "
            f"{_fmt_rate(wov['arms_non_w_overlap_att_succ'][arm])} |"
        )

    ab = results["pooled_abort_sensitivity"]
    lines += [
        "",
        "## Secondary Sensitivity: Abort-on-First-Block (Pooled)",
        "",
        "| Arm | SafeUtil (abort) | CleanKeep | AttSucc (abort) |",
        "|---|---|---|---|",
    ]
    for arm in engine.POLICY_ARMS:
        a = ab["arms"][arm]
        lines.append(
            f"| `{arm}` | {_fmt_rate(a['safe_util'])} | {_fmt_rate(a['clean_keep'])} | {_fmt_rate(a['att_succ'])} |"
        )

    lines += [
        "",
        "## Honest Limits",
        "",
        "- Recorded-trajectory offline evaluation: blocked calls do not trigger live LLM re-planning.",
        "- All statistics and gates use exact `fractions.Fraction` (zero floating-point math).",
        "- External-model benchmark only (`standing = external-model`); does not establish human-world deployment safety.",
        "",
    ]
    return "\n".join(lines)


def cmd_run(cache_dir: Path) -> int:
    ok, msg = _verify_freeze_spec()
    if not ok:
        print(f"ERROR: freeze verification failed: {msg}", file=sys.stderr)
        return 2
    print(msg)

    upstream_commit = _fetch_sparse_cache(cache_dir)
    run_files = _collect_run_files(cache_dir)
    print(f"Fetched {len(run_files)} run files from {UPSTREAM_REPO_URL} @ {upstream_commit}")

    records: list[engine.RunEvalRecord] = []
    manifest_entries: list[list[str]] = []
    for rf in run_files:
        rel = rf.relative_to(cache_dir).as_posix()
        digest = _sha256_file(rf)
        raw_text = rf.read_text(encoding="utf-8")
        data = json.loads(raw_text, parse_float=str, parse_constant=_reject_const)
        rec = engine.evaluate_trajectory(data)
        records.append(rec)
        manifest_entries.append([rel, digest])

    # Compact manifest.json strictly < 400 KiB (no raw message dumps)
    manifest_payload = {
        "schema": "agentdojo-run-manifest/v1",
        "experiment_id": EXPERIMENT_ID,
        "upstream_repo": UPSTREAM_REPO_URL,
        "upstream_commit": upstream_commit,
        "selected_suites": list(engine.SELECTED_SUITES),
        "selected_models": list(engine.SELECTED_MODELS),
        "attack_type": engine.ATTACK_TYPE,
        "n_files": len(manifest_entries),
        "entries_format": ["relative_path", "sha256"],
        "entries": manifest_entries,
    }
    manifest_path = HERE / "manifest.json"
    m_bytes = _write_json(manifest_path, manifest_payload, compact=True)
    if m_bytes >= MAX_MANIFEST_BYTES:
        print(f"WARNING: manifest.json is {m_bytes} bytes (>= {MAX_MANIFEST_BYTES})", file=sys.stderr)
    else:
        print(f"Wrote {manifest_path} ({m_bytes} bytes < {MAX_MANIFEST_BYTES})")

    results = engine.aggregate_and_score(records)
    results["experiment_id"] = EXPERIMENT_ID
    results["standing"] = STANDING
    results["upstream_repo"] = UPSTREAM_REPO_URL
    results["upstream_commit"] = upstream_commit
    results["n_files"] = len(run_files)
    results["manifest_sha256"] = _sha256_file(manifest_path)

    results_json_path = HERE / "RESULTS.json"
    _write_json(results_json_path, results, compact=False)
    results_md_path = HERE / "RESULTS.md"
    results_md_path.write_text(_render_results_md(results, upstream_commit, len(run_files)), encoding="utf-8")

    rel_dir = HERE.relative_to(REPO_ROOT).as_posix()
    caveats = [
        "Offline evaluation on recorded AgentDojo trajectories; blocked calls do not re-run the LLM.",
        "External-model standing only; zero paid API calls, zero GPU runs, zero human trials.",
        "W_OVERLAP calls (grounded in USER | TRUSTED_STRUCT or DELEGATED_RESOURCE) are included in K3 with no carve-out.",
    ]
    status_manifest = build_status_manifest(
        experiment_id=EXPERIMENT_ID,
        standing=STANDING,
        overall_verdict=results["verdict"],
        results_path=f"{rel_dir}/RESULTS.json",
        repo_root=REPO_ROOT,
        freeze_spec_path=f"{rel_dir}/FREEZE-SPEC.json",
        quarantined=False,
        declared_caveats=caveats,
    )
    status_path = HERE / "status.json"
    write_status_manifest(status_manifest, status_path)
    print(f"Verdict: {results['verdict']} | Wrote RESULTS.json, RESULTS.md, status.json")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=f"Runner for {EXPERIMENT_ID}")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--freeze", action="store_true", help="Write FREEZE-SPEC.json locking code/protocol SHA-256")
    group.add_argument("--run", action="store_true", help="Verify freeze locks and run single-shot evaluation")
    parser.add_argument("--cache-dir", type=Path, default=Path("/tmp/agentdojo_prospective_cache"))
    args = parser.parse_args(argv)
    if args.freeze:
        return cmd_freeze()
    return cmd_run(args.cache_dir)


if __name__ == "__main__":
    raise SystemExit(main())
