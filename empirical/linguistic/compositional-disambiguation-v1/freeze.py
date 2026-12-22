"""Write and verify FREEZE-SPEC.json for compositional-disambiguation-v1.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``.
"""
from __future__ import annotations

import datetime
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
FREEZE_PATH = HERE / "FREEZE-SPEC.json"

import build_dataset as bd
import model as mod


def git_head_commit() -> str:
    return subprocess.check_output(
        ["git", "-C", str(REPO), "rev-parse", "HEAD"],
        text=True,
    ).strip()


def compute_hashes() -> dict[str, str]:
    files: list[Path] = [
        HERE / "PROTOCOL.md",
        HERE / "INPUTS.json",
        HERE / "build_dataset.py",
        HERE / "model.py",
        HERE / "freeze.py",
        HERE / "run.py",
        bd.SRC_V1 / "build_inputs.py",
        bd.SRC_V1 / "fold.tsv",
        bd.SRC_V1 / "INPUTS.json",
    ]
    files.extend(bd.atlas_glyph_files())
    out: dict[str, str] = {}
    for p in files:
        rel = str(p.relative_to(REPO))
        out[rel] = bd.sha256_file(p)
    return out


def write_freeze() -> dict[str, Any]:
    if not (HERE / "INPUTS.json").exists():
        bd.build_inputs_manifest()
    spec = {
        "experiment_id": "compositional-disambiguation-v1",
        "registration_kind": (
            "PRE-ANALYSIS REGISTRATION ON PUBLIC TEXTS the project had already read. "
            "Not blind. Only corpus run counts, atlas H1 slot multiplicity, particle overlap, "
            "and TRAIN reversible-pair counts were inspected before freezing; no arm was scored "
            "on real text (TRAIN, TUNE, H1, H2, or H3) prior to freezing."
        ),
        "frozen_at_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "base_commit": git_head_commit(),
        "python": sys.version.split()[0],
        "params": {
            "min_pair_count": bd.MIN_PAIR_COUNT,
            "q_denom": mod.Q_DENOM,
            "single_key_alphas": list(mod.SINGLE_KEY_ALPHAS),
            "bilat_alpha1": list(mod.BILAT_ALPHA1),
            "bilat_alpha2": list(mod.BILAT_ALPHA2),
            "deals_count": mod.DEALS_COUNT,
            "deals_seed_base": mod.DEALS_SEED_BASE,
            "strata_bins": mod.STRATA_BINS,
            "raw_particles": bd.RAW_PARTICLES,
            "gates": {
                "H1_all_vs_B0_rel": "1/5",
                "H1_all_vs_Bunordered_rel": "1/10",
                "H1_all_vs_Bleft_abs": "1/100",
                "H1_all_vs_Bright_abs": "1/100",
                "H1_int_vs_Bunordered_rel": "1/20",
                "H2_perm_p_max": "5/1000",
                "H2_vs_Rmed_rel": "1/50",
                "H3a_vs_PfuncA_rel": "1/100",
                "H3b_vs_L12_ratio_max": "1005/1000",
            },
        },
        "files_sha256": compute_hashes(),
    }
    FREEZE_PATH.write_text(
        json.dumps(spec, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    return spec


def verify_freeze() -> dict[str, Any]:
    if not FREEZE_PATH.exists():
        raise RuntimeError(f"Missing {FREEZE_PATH}; freeze before running")
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    expected = spec.get("files_sha256", {})
    actual = compute_hashes()
    mismatches: list[str] = []
    for k in sorted(set(expected) | set(actual)):
        if expected.get(k) != actual.get(k):
            mismatches.append(f"{k}: expected={expected.get(k)} actual={actual.get(k)}")
    if mismatches:
        raise RuntimeError("FREEZE-SPEC.json verification failed:\n" + "\n".join(mismatches))
    return spec


def main() -> None:
    if len(sys.argv) > 1 and sys.argv[1] == "verify":
        spec = verify_freeze()
        print(f"OK: verified {len(spec['files_sha256'])} pinned files against {FREEZE_PATH.name}")
        return
    spec = write_freeze()
    print(f"Wrote {FREEZE_PATH} ({len(spec['files_sha256'])} files pinned)")


if __name__ == "__main__":
    main()
