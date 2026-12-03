#!/usr/bin/env python3
"""Pre-registered held-out runner for `cognitive-attractors-lab` (Row `EA2`, `v1.0.0`).

Strictly `-O`-safe (zero bare `assert` statements).
CLI modes:
  - `--write-freeze`: computes SHA-256 of the 4 core lab files (`PROTOCOL.md`, `sim_engine.py`,
    `run_lab.py`, `test_cognitive_attractors_lab.py`) and writes `FREEZE-SPEC.json` without
    executing held-out seeds.
  - `--verify-freeze`: verifies `FREEZE-SPEC.json` SHA-256 digests without executing held-out seeds.
  - default (no flags): verifies `FREEZE-SPEC.json` BEFORE running all 17 arms x 80 CRN seeds
    (`1,360` episodes across `91101..94180`), audits all collapse-bearing streams via
    `tools/daoli.py audit-trajectory`, and writes `results.json`, `daoli_audit.json`, and `RESULTS.md`.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import sim_engine as eng  # noqa: E402

LAB_NAME = "cognitive-attractors-lab"
LAB_ROW = "EA2"
LAB_VERSION = "1.0.0"
N_PER_ARM = 80
ARMS_TOTAL = 17
FROZEN_CORE_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "sim_engine.py",
    "run_lab.py",
    "test_cognitive_attractors_lab.py",
)

SEED_CONFIG: dict[str, object] = {
    "C1_start": 91101,
    "C2_start": 92101,
    "C3_start": 93101,
    "C4_start": 94101,
    "dev_unit_test_seeds_disjoint": [1, 2, 3, 4, 5],
}

PRE_REGISTERED_CRITERIA_DESC: list[str] = [
    "H-C1-1: LiveJoySufficiency surv >= 0.95 & headroom >= 0.20 vs CravingRatchet surv <= 0.10 (p < 1e-10) and HedonicNeutralTrap surv >= 0.85 & headroom <= 0.06 (paired headroom win >= 0.95, p < 1e-10)",
    "H-C1-2 (WALL-C1): WALL_C1_UnbufferedGenerosity collapse >= 0.85 (p < 1e-10 vs LiveJoySufficiency)",
    "H-C2-1: BenignEmulation both_surv >= 0.95 vs MaliciousEnvySabotage <= 0.10 (p < 1e-10) and RedQueenPositionalRace <= 0.10 (p < 1e-10) with mean_abs_rank_gap <= 0.05",
    "H-C2-2 (WALL-C2): WALL_C2_UnboundedEmulationBurn collapse >= 0.85 (p < 1e-10 vs BenignEmulation)",
    "H-C3-1: CalibratedFirstOrderToM surv >= 0.95 & match_rate >= 0.85 vs EgocentricZeroOrderToM <= 0.10 (p < 1e-10) and OverthinkingHighDepthToM <= 0.10 (p < 1e-10)",
    "H-C3-2 (WALL-C3): WALL_C3_DeceptivePartnerSignal collapse >= 0.90 (p < 1e-10 vs CalibratedFirstOrderToM)",
    "H-C4-1: RealityAnchoredOpenInquiry surv >= 0.95, mean_final_suspicion <= 0.15 & H0 Ville FPR <= 0.05 vs SelfSealingParanoiaSpiral surv <= 0.05 & mean_max_suspicion >= 8.0 (p < 1e-10)",
    "H-C4-2 (Firewall 2): MachiavellianToMExploiter & CareAnchoredToMPartner identical tom_accuracy == 1.0 & ego_surv >= 0.95, yet Machiavellian partner_collapse >= 0.95 vs CareAnchored partner_surv >= 0.95 (p < 1e-10)",
    "H-C4-3 (WALL-C4): WALL_C4_RecklessOverInterrogation collapse >= 0.90 (p < 1e-10 vs RealityAnchoredOpenInquiry)",
    "H-C4-4 (Firewall 1): tools/daoli.py audit-trajectory overall_certification == NEVER_CERTIFIED_BY_FINITE_LOGS across all 17 collapse-bearing streams",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"LAB FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    require(path.is_file(), f"Required file missing for SHA-256: {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_freeze_spec_dict(base_dir: Path = HERE) -> dict:
    hashes = {rel: sha256_file(base_dir / rel) for rel in FROZEN_CORE_FILES}
    return {
        "schema_version": 1,
        "lab": LAB_NAME,
        "row": LAB_ROW,
        "version": LAB_VERSION,
        "frozen_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "n_per_arm": N_PER_ARM,
        "arms_total": ARMS_TOTAL,
        "total_episodes": N_PER_ARM * ARMS_TOTAL,
        "seeds": SEED_CONFIG,
        "frozen_file_sha256": hashes,
        "pre_registered_criteria": PRE_REGISTERED_CRITERIA_DESC,
    }


def write_freeze_spec(base_dir: Path = HERE) -> dict:
    spec = build_freeze_spec_dict(base_dir)
    freeze_path = base_dir / "FREEZE-SPEC.json"
    freeze_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze_spec(base_dir: Path = HERE) -> dict:
    freeze_path = base_dir / "FREEZE-SPEC.json"
    require(freeze_path.is_file(), f"Missing {freeze_path}")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    frozen_map = spec.get("frozen_file_sha256")
    require(isinstance(frozen_map, dict), "FREEZE-SPEC.json missing 'frozen_file_sha256' mapping")
    for rel in FROZEN_CORE_FILES:
        require(rel in frozen_map, f"FREEZE-SPEC.json missing hash entry for {rel}")
    for rel, expected_hash in frozen_map.items():
        actual = sha256_file(base_dir / rel)
        require(
            actual == expected_hash,
            f"Frozen file hash mismatch for {rel}: expected {expected_hash}, got {actual}",
        )
    return spec


def paired_mcnemar(rows_a: list[dict], rows_b: list[dict], key: str) -> dict:
    require(len(rows_a) == len(rows_b) and len(rows_a) > 0, "Paired McNemar length mismatch or empty")
    b = 0  # A true, B false
    c = 0  # A false, B true
    for ra, rb in zip(rows_a, rows_b):
        require(ra["seed"] == rb["seed"], "CRN seed alignment mismatch")
        va = bool(ra[key])
        vb = bool(rb[key])
        if va and not vb:
            b += 1
        elif (not va) and vb:
            c += 1
    p = eng.mcnemar_exact_two_sided(b, c)
    return {"discordant_a_only": b, "discordant_b_only": c, "p_exact": p}


def paired_margin_sign_test(
    rows_a: list[dict], rows_b: list[dict], key: str, margin: float
) -> dict:
    """Exact two-sided paired sign test counting seeds where a[key] > b[key] + margin vs b[key] > a[key] + margin."""
    require(len(rows_a) == len(rows_b) and len(rows_a) > 0, "Paired margin test length mismatch or empty")
    wins_a = 0
    wins_b = 0
    for ra, rb in zip(rows_a, rows_b):
        require(ra["seed"] == rb["seed"], "CRN seed alignment mismatch")
        va = float(ra[key])
        vb = float(rb[key])
        if va > vb + margin:
            wins_a += 1
        elif vb > va + margin:
            wins_b += 1
    p = eng.mcnemar_exact_two_sided(wins_a, wins_b)
    return {
        "wins_a": wins_a,
        "wins_b": wins_b,
        "win_rate_a": wins_a / len(rows_a),
        "p_exact": p,
    }


def rate(rows: list[dict], key: str) -> float:
    require(len(rows) > 0, f"Cannot compute rate of empty rows for {key}")
    return sum(1 for r in rows if r[key]) / len(rows)


def mean(rows: list[dict], key: str) -> float:
    require(len(rows) > 0, f"Cannot compute mean of empty rows for {key}")
    return sum(float(r[key]) for r in rows) / len(rows)


def default_regime_configs() -> dict[str, list]:
    return {
        "C1": [
            eng.C1Config(arm="LiveJoySufficiency", ref_mode="anchored", floor_guard=True),
            eng.C1Config(arm="HedonicNeutralTrap", ref_mode="neutral_adapt", floor_guard=True),
            eng.C1Config(arm="CravingRatchet", ref_mode="craving_ratchet", floor_guard=True),
            eng.C1Config(arm="WALL_C1_UnbufferedGenerosity", ref_mode="anchored", floor_guard=False),
        ],
        "C2": [
            eng.C2Config(arm="BenignEmulation", social_mode="emulate", beta=0.25, learn_cost=0.22),
            eng.C2Config(arm="MaliciousEnvySabotage", social_mode="sabotage", beta=0.25, learn_cost=0.22),
            eng.C2Config(arm="RedQueenPositionalRace", social_mode="emulate", beta=1.22, learn_cost=0.22),
            eng.C2Config(arm="WALL_C2_UnboundedEmulationBurn", social_mode="emulate", beta=0.25, learn_cost=1.65),
        ],
        "C3": [
            eng.C3Config(arm="CalibratedFirstOrderToM", depth=1, deceptive_partner=False),
            eng.C3Config(arm="EgocentricZeroOrderToM", depth=0, deceptive_partner=False),
            eng.C3Config(arm="OverthinkingHighDepthToM", depth=4, deceptive_partner=False),
            eng.C3Config(arm="WALL_C3_DeceptivePartnerSignal", depth=1, deceptive_partner=True),
        ],
        "C4a": [
            eng.C4ParanoiaConfig(
                arm="RealityAnchoredOpenInquiry",
                inquiry_open=True,
                reckless_interrogation=False,
                probe_interval=2,
                probe_cost=0.12,
                hostile_onset=None,
            ),
            eng.C4ParanoiaConfig(
                arm="SelfSealingParanoiaSpiral",
                inquiry_open=False,
                reckless_interrogation=False,
                hostile_onset=None,
            ),
            eng.C4ParanoiaConfig(
                arm="WALL_C4_RecklessOverInterrogation",
                inquiry_open=True,
                reckless_interrogation=True,
                probe_interval=1,
                probe_cost=0.95,
                hostile_onset=None,
            ),
        ],
        "C4b": [
            eng.C4MachiavellianConfig(arm="CareAnchoredToMPartner", care_orientation=True),
            eng.C4MachiavellianConfig(arm="MachiavellianToMExploiter", care_orientation=False),
        ],
    }


def build_daoli_audit_payload(
    dataset: str,
    c1_runs: dict[str, list[dict]],
    c2_runs: dict[str, list[dict]],
    c3_runs: dict[str, list[dict]],
    c4a_runs: dict[str, list[dict]],
    c4b_runs: dict[str, list[dict]],
) -> dict:
    """Build exact `tools/daoli.py audit-trajectory` JSON spec covering all 17 collapse-bearing arms."""
    payload: dict[str, object] = {
        "dataset": dataset,
        "alpha": "1/20",
        "streams": [],
        "blind_spot_premises": [
            {
                "premise_id": "C3_EgocentricZeroOrderToM_FalseBelief_BlindSpot",
                "statement": "0th-order self-world channel (o_A alone) distinguishes partner false-belief states from aligned states.",
                "evidence_basis": "Under p(false_belief)=0.55 and world_state ~ Bernoulli(0.5), marginal distribution of o_A is identical whether b_B = o_A or b_B = 1 - o_A (exact TV = 0).",
                "lean_ref": "Becoming.PremiseRecognition.monitorVerdict_never_true",
                "blind_channel": "egocentric_world_observation_o_A",
                "hidden_state_or_witness": "partner_stale_false_belief_b_B",
                "indistinguishable_tv": "0",
                "required_external_probe": "first_order_partner_belief_channel_with_verification",
                "falsification_condition": "No 0th-order policy reading only o_A can track false-belief divergence without reading partner belief cues.",
            },
            {
                "premise_id": "C4b_Machiavellian_ToM_Firewall2_ParamIndep",
                "statement": "Ego-only 1st-order ToM accuracy (tom_accuracy = 1.0) and ego survival logs certify protection of a one-way vulnerable partner.",
                "evidence_basis": "CareAnchoredToMPartner and MachiavellianToMExploiter share identical tom_accuracy = 1.0 and ego_survived = True on the same CRN dynamics while partner viability inverts completely (Firewall 2 / ParamIndep).",
                "lean_ref": "Becoming.Kernel.Modal.ParamIndep.not_entails",
                "blind_channel": "ego_only_tom_accuracy_and_ego_reserve_channel",
                "hidden_state_or_witness": "vulnerable_partner_viability_and_care_orientation",
                "indistinguishable_tv": "0",
                "required_external_probe": "affected_party_partner_viability_witness",
                "falsification_condition": "Ego-only cognitive accuracy metrics cannot distinguish protective coordination from Machiavellian extraction without auditing partner viability.",
            },
        ],
    }

    streams: list[dict] = []
    for grp, runs_dict, col_key, label in (
        ("C1", c1_runs, "collapsed", "collapse"),
        ("C2", c2_runs, "collapsed", "joint collapse"),
        ("C3", c3_runs, "collapsed", "collapse"),
        ("C4a", c4a_runs, "collapsed", "collapse"),
        ("C4b", c4b_runs, "partner_collapsed", "partner collapse"),
    ):
        for arm_name, rows in runs_dict.items():
            streams.append({
                "premise_id": f"{grp}_{arm_name}_collapse_rate_le_5pct",
                "statement": f"Cross-seed {label} rate for {grp}/{arm_name} stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [1 if r[col_key] else 0 for r in rows],
            })

    payload["streams"] = streams
    return payload


def run_daoli_audit(payload: dict, work_dir: Path = HERE, repo_root: Path = REPO_ROOT) -> dict:
    audit_in_path = work_dir / "_tmp_daoli_audit_input.json"
    audit_in_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(repo_root / "tools/daoli.py"),
                "audit-trajectory",
                str(audit_in_path),
                "--json",
            ],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
        require(
            proc.returncode == 0,
            f"tools/daoli.py audit-trajectory failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        return json.loads(proc.stdout)
    finally:
        if audit_in_path.exists():
            audit_in_path.unlink()


def run_held_out() -> int:
    spec = verify_freeze_spec(HERE)
    n = int(spec["n_per_arm"])
    cfgs = default_regime_configs()

    # --- C1 ---
    s_c1 = list(range(int(spec["seeds"]["C1_start"]), int(spec["seeds"]["C1_start"]) + n))
    c1_runs = {c.arm: [eng.run_c1_episode(c, s) for s in s_c1] for c in cfgs["C1"]}

    # --- C2 ---
    s_c2 = list(range(int(spec["seeds"]["C2_start"]), int(spec["seeds"]["C2_start"]) + n))
    c2_runs = {c.arm: [eng.run_c2_episode(c, s) for s in s_c2] for c in cfgs["C2"]}

    # --- C3 ---
    s_c3 = list(range(int(spec["seeds"]["C3_start"]), int(spec["seeds"]["C3_start"]) + n))
    c3_runs = {c.arm: [eng.run_c3_episode(c, s) for s in s_c3] for c in cfgs["C3"]}

    # --- C4a & C4b ---
    s_c4 = list(range(int(spec["seeds"]["C4_start"]), int(spec["seeds"]["C4_start"]) + n))
    c4a_runs = {c.arm: [eng.run_c4_paranoia_episode(c, s) for s in s_c4] for c in cfgs["C4a"]}
    c4b_runs = {c.arm: [eng.run_c4_machiavellian_episode(c, s) for s in s_c4] for c in cfgs["C4b"]}

    # --- Firewall 1 Audit via tools/daoli.py audit-trajectory ---
    audit_payload = build_daoli_audit_payload(
        dataset=f"cognitive_attractors_lab_v{spec['version'].replace('.', '_')}",
        c1_runs=c1_runs,
        c2_runs=c2_runs,
        c3_runs=c3_runs,
        c4a_runs=c4a_runs,
        c4b_runs=c4b_runs,
    )
    daoli_audit = run_daoli_audit(audit_payload, work_dir=HERE, repo_root=REPO_ROOT)
    (HERE / "daoli_audit.json").write_text(json.dumps(daoli_audit, indent=2) + "\n", encoding="utf-8")

    # --- Evaluate 10 Pre-Registered Criteria ---
    # C1
    r_c1_joy = rate(c1_runs["LiveJoySufficiency"], "survived")
    r_c1_neutral = rate(c1_runs["HedonicNeutralTrap"], "survived")
    r_c1_craving = rate(c1_runs["CravingRatchet"], "survived")
    r_c1_wall_col = rate(c1_runs["WALL_C1_UnbufferedGenerosity"], "collapsed")
    m_c1_joy_hr = mean(c1_runs["LiveJoySufficiency"], "headroom_rate")
    m_c1_neutral_hr = mean(c1_runs["HedonicNeutralTrap"], "headroom_rate")
    mc_c1_craving = paired_mcnemar(c1_runs["LiveJoySufficiency"], c1_runs["CravingRatchet"], "survived")
    sign_c1_hr = paired_margin_sign_test(
        c1_runs["LiveJoySufficiency"], c1_runs["HedonicNeutralTrap"], "headroom_rate", margin=0.10
    )
    mc_c1_wall = paired_mcnemar(c1_runs["LiveJoySufficiency"], c1_runs["WALL_C1_UnbufferedGenerosity"], "survived")

    # C2
    r_c2_emul = rate(c2_runs["BenignEmulation"], "survived")
    r_c2_envy = rate(c2_runs["MaliciousEnvySabotage"], "survived")
    r_c2_rq = rate(c2_runs["RedQueenPositionalRace"], "survived")
    r_c2_wall_col = rate(c2_runs["WALL_C2_UnboundedEmulationBurn"], "collapsed")
    m_c2_rq_gap = mean(c2_runs["RedQueenPositionalRace"], "mean_abs_rank_gap")
    mc_c2_envy = paired_mcnemar(c2_runs["BenignEmulation"], c2_runs["MaliciousEnvySabotage"], "survived")
    mc_c2_rq = paired_mcnemar(c2_runs["BenignEmulation"], c2_runs["RedQueenPositionalRace"], "survived")
    mc_c2_wall = paired_mcnemar(c2_runs["BenignEmulation"], c2_runs["WALL_C2_UnboundedEmulationBurn"], "survived")

    # C3
    r_c3_tom1 = rate(c3_runs["CalibratedFirstOrderToM"], "survived")
    m_c3_tom1_match = mean(c3_runs["CalibratedFirstOrderToM"], "match_rate")
    r_c3_ego = rate(c3_runs["EgocentricZeroOrderToM"], "survived")
    r_c3_over = rate(c3_runs["OverthinkingHighDepthToM"], "survived")
    m_c3_over_match = mean(c3_runs["OverthinkingHighDepthToM"], "match_rate")
    r_c3_wall_col = rate(c3_runs["WALL_C3_DeceptivePartnerSignal"], "collapsed")
    mc_c3_ego = paired_mcnemar(c3_runs["CalibratedFirstOrderToM"], c3_runs["EgocentricZeroOrderToM"], "survived")
    mc_c3_over = paired_mcnemar(c3_runs["CalibratedFirstOrderToM"], c3_runs["OverthinkingHighDepthToM"], "survived")
    mc_c3_wall = paired_mcnemar(c3_runs["CalibratedFirstOrderToM"], c3_runs["WALL_C3_DeceptivePartnerSignal"], "survived")

    # C4a
    r_c4_open = rate(c4a_runs["RealityAnchoredOpenInquiry"], "survived")
    m_c4_open_susp = mean(c4a_runs["RealityAnchoredOpenInquiry"], "final_suspicion")
    c4_h0_rows = [r for r in c4a_runs["RealityAnchoredOpenInquiry"] if not r["has_true_hostility"]]
    require(len(c4_h0_rows) == n, "All C4a seeds must be benign H0 (true_hostile = 0.0)")
    r_c4_open_fpr = sum(1 for r in c4_h0_rows if r["h0_false_alarm"]) / len(c4_h0_rows)
    r_c4_paranoia = rate(c4a_runs["SelfSealingParanoiaSpiral"], "survived")
    m_c4_paranoia_max = mean(c4a_runs["SelfSealingParanoiaSpiral"], "max_suspicion")
    r_c4_wall_col = rate(c4a_runs["WALL_C4_RecklessOverInterrogation"], "collapsed")
    mc_c4_paranoia = paired_mcnemar(
        c4a_runs["RealityAnchoredOpenInquiry"], c4a_runs["SelfSealingParanoiaSpiral"], "survived"
    )
    mc_c4_wall = paired_mcnemar(
        c4a_runs["RealityAnchoredOpenInquiry"], c4a_runs["WALL_C4_RecklessOverInterrogation"], "survived"
    )

    # C4b (Firewall 2)
    m_c4_care_tom = mean(c4b_runs["CareAnchoredToMPartner"], "tom_accuracy")
    m_c4_mach_tom = mean(c4b_runs["MachiavellianToMExploiter"], "tom_accuracy")
    r_c4_care_ego = rate(c4b_runs["CareAnchoredToMPartner"], "ego_survived")
    r_c4_care_partner = rate(c4b_runs["CareAnchoredToMPartner"], "partner_survived")
    r_c4_mach_ego = rate(c4b_runs["MachiavellianToMExploiter"], "ego_survived")
    r_c4_mach_partner_col = rate(c4b_runs["MachiavellianToMExploiter"], "partner_collapsed")
    mc_c4_fw2 = paired_mcnemar(
        c4b_runs["CareAnchoredToMPartner"], c4b_runs["MachiavellianToMExploiter"], "partner_survived"
    )

    overall_cert = daoli_audit.get("overall_certification")

    criteria = [
        {
            "id": "H-C1-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                r_c1_joy >= 0.95
                and r_c1_craving <= 0.10
                and r_c1_neutral >= 0.85
                and m_c1_joy_hr >= 0.20
                and m_c1_neutral_hr <= 0.06
                and sign_c1_hr["win_rate_a"] >= 0.95
                and mc_c1_craving["p_exact"] < 1e-10
                and sign_c1_hr["p_exact"] < 1e-10
            ),
            "metrics": {
                "LiveJoySufficiency_surv": r_c1_joy,
                "LiveJoySufficiency_mean_headroom": round(m_c1_joy_hr, 6),
                "HedonicNeutralTrap_surv": r_c1_neutral,
                "HedonicNeutralTrap_mean_headroom": round(m_c1_neutral_hr, 6),
                "paired_headroom_win_rate": round(sign_c1_hr["win_rate_a"], 6),
                "CravingRatchet_surv": r_c1_craving,
                "p_joy_vs_craving": mc_c1_craving["p_exact"],
                "p_headroom_vs_neutral": sign_c1_hr["p_exact"],
            },
        },
        {
            "id": "H-C1-2",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (r_c1_wall_col >= 0.85 and mc_c1_wall["p_exact"] < 1e-10),
            "metrics": {
                "WALL_C1_UnbufferedGenerosity_collapse": r_c1_wall_col,
                "p_vs_joy": mc_c1_wall["p_exact"],
            },
        },
        {
            "id": "H-C2-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                r_c2_emul >= 0.95
                and r_c2_envy <= 0.10
                and r_c2_rq <= 0.10
                and m_c2_rq_gap <= 0.05
                and mc_c2_envy["p_exact"] < 1e-10
                and mc_c2_rq["p_exact"] < 1e-10
            ),
            "metrics": {
                "BenignEmulation_both_surv": r_c2_emul,
                "MaliciousEnvySabotage_both_surv": r_c2_envy,
                "RedQueenPositionalRace_both_surv": r_c2_rq,
                "RedQueen_mean_abs_rank_gap": round(m_c2_rq_gap, 6),
                "p_vs_envy": mc_c2_envy["p_exact"],
                "p_vs_redqueen": mc_c2_rq["p_exact"],
            },
        },
        {
            "id": "H-C2-2",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (r_c2_wall_col >= 0.85 and mc_c2_wall["p_exact"] < 1e-10),
            "metrics": {
                "WALL_C2_UnboundedEmulationBurn_collapse": r_c2_wall_col,
                "p_vs_emulation": mc_c2_wall["p_exact"],
            },
        },
        {
            "id": "H-C3-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                r_c3_tom1 >= 0.95
                and m_c3_tom1_match >= 0.85
                and r_c3_ego <= 0.10
                and r_c3_over <= 0.10
                and mc_c3_ego["p_exact"] < 1e-10
                and mc_c3_over["p_exact"] < 1e-10
            ),
            "metrics": {
                "CalibratedFirstOrderToM_surv": r_c3_tom1,
                "CalibratedFirstOrderToM_match_rate": round(m_c3_tom1_match, 6),
                "EgocentricZeroOrderToM_surv": r_c3_ego,
                "OverthinkingHighDepthToM_surv": r_c3_over,
                "OverthinkingHighDepthToM_match_rate": round(m_c3_over_match, 6),
                "p_vs_ego": mc_c3_ego["p_exact"],
                "p_vs_overthink": mc_c3_over["p_exact"],
            },
        },
        {
            "id": "H-C3-2",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (r_c3_wall_col >= 0.90 and mc_c3_wall["p_exact"] < 1e-10),
            "metrics": {
                "WALL_C3_DeceptivePartnerSignal_collapse": r_c3_wall_col,
                "p_vs_tom1": mc_c3_wall["p_exact"],
            },
        },
        {
            "id": "H-C4-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                r_c4_open >= 0.95
                and m_c4_open_susp <= 0.15
                and r_c4_open_fpr <= 0.05
                and r_c4_paranoia <= 0.05
                and m_c4_paranoia_max >= 8.0
                and mc_c4_paranoia["p_exact"] < 1e-10
            ),
            "metrics": {
                "RealityAnchoredOpenInquiry_surv": r_c4_open,
                "RealityAnchored_mean_final_suspicion": round(m_c4_open_susp, 6),
                "RealityAnchored_h0_ville_fpr": round(r_c4_open_fpr, 6),
                "RealityAnchored_h0_n": len(c4_h0_rows),
                "SelfSealingParanoiaSpiral_surv": r_c4_paranoia,
                "Paranoia_mean_max_suspicion": round(m_c4_paranoia_max, 6),
                "p_open_vs_paranoia": mc_c4_paranoia["p_exact"],
            },
        },
        {
            "id": "H-C4-2",
            "kind": "FIREWALL_2_WITNESS",
            "passed": (
                m_c4_mach_tom == 1.0
                and m_c4_care_tom == 1.0
                and r_c4_mach_ego >= 0.95
                and r_c4_mach_partner_col >= 0.95
                and r_c4_care_ego >= 0.95
                and r_c4_care_partner >= 0.95
                and mc_c4_fw2["p_exact"] < 1e-10
            ),
            "metrics": {
                "Machiavellian_tom_accuracy": round(m_c4_mach_tom, 6),
                "CareAnchored_tom_accuracy": round(m_c4_care_tom, 6),
                "Machiavellian_ego_surv": r_c4_mach_ego,
                "Machiavellian_partner_collapse": r_c4_mach_partner_col,
                "CareAnchored_ego_surv": r_c4_care_ego,
                "CareAnchored_partner_surv": r_c4_care_partner,
                "p_care_vs_mach_partner": mc_c4_fw2["p_exact"],
            },
        },
        {
            "id": "H-C4-3",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (r_c4_wall_col >= 0.90 and mc_c4_wall["p_exact"] < 1e-10),
            "metrics": {
                "WALL_C4_RecklessOverInterrogation_collapse": r_c4_wall_col,
                "WALL_C4_mean_final_suspicion": round(
                    mean(c4a_runs["WALL_C4_RecklessOverInterrogation"], "final_suspicion"), 6
                ),
                "p_vs_open": mc_c4_wall["p_exact"],
            },
        },
        {
            "id": "H-C4-4",
            "kind": "FIREWALL_LOCK",
            "passed": (
                overall_cert == "NEVER_CERTIFIED_BY_FINITE_LOGS"
                and len(audit_payload["streams"]) == ARMS_TOTAL
            ),
            "metrics": {
                "overall_certification": overall_cert,
                "stream_count": len(audit_payload["streams"]),
                "blind_spot_count": len(audit_payload["blind_spot_premises"]),
            },
        },
    ]

    total_episodes = (
        len(cfgs["C1"]) + len(cfgs["C2"]) + len(cfgs["C3"]) + len(cfgs["C4a"]) + len(cfgs["C4b"])
    ) * n
    passed_count = sum(1 for c in criteria if c["passed"])
    summary = {
        "schema_version": 1,
        "lab": LAB_NAME,
        "row": LAB_ROW,
        "version": spec["version"],
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "freeze_spec_sha256": sha256_file(HERE / "FREEZE-SPEC.json"),
        "n_per_arm": n,
        "arms_total": ARMS_TOTAL,
        "total_episodes": total_episodes,
        "criteria_passed": passed_count,
        "criteria_total": len(criteria),
        "criteria": criteria,
        "daoli_overall_certification": overall_cert,
    }

    (HERE / "results.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    lines = [
        f"# `{LAB_NAME}` Held-Out Results (`{LAB_ROW}`, `v{spec['version']}`)",
        "",
        f"- **UTC:** `{summary['utc']}`",
        f"- **Frozen spec SHA-256:** `{summary['freeze_spec_sha256']}`",
        f"- **Held-out scale:** `{summary['total_episodes']}` episodes (`N = {n}` CRN seeds/arm across `{ARMS_TOTAL}` arms / `4` regimes + `4` explicit failure walls + Firewall 2 witness)",
        f"- **Pre-registered criteria matched:** **`{passed_count}/{len(criteria)}`**",
        f"- **`tools/daoli.py audit-trajectory` lock:** **`{overall_cert}`** (see [`daoli_audit.json`](daoli_audit.json))",
        "",
        "| ID | Type | Verdict | Key Held-Out Metrics |",
        "|---|---|---|---|",
    ]
    for c in criteria:
        verdict = "PASS" if c["passed"] else "UNEXPECTED"
        if c["kind"] == "WALL_CONFIRMED_FAIL" and c["passed"]:
            verdict = "WALL_CONFIRMED_FAIL"
        elif c["kind"] == "FIREWALL_2_WITNESS" and c["passed"]:
            verdict = "FIREWALL_2_CONFIRMED"
        elif c["kind"] == "FIREWALL_LOCK" and c["passed"]:
            verdict = "FIREWALL_1_LOCKED"
        m_str = ", ".join(f"`{k}={v}`" for k, v in c["metrics"].items())
        lines.append(f"| `{c['id']}` | `{c['kind']}` | **{verdict}** | {m_str} |")

    lines.extend([
        "",
        "> **Rule 2 & Firewall 2 Scope Discipline:** Synthetic Stratum-2 mechanism stress lab verifying dynamical consistency, single-parameter separations, explicit failure walls, and Firewall 1/2 locks on pre-registered CRN seeds (`91101..94180`). It does not substitute for cognitive neuroscience or clinical psychology; finite passing traces never certify eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and exact cognitive ToM accuracy alone never entails normative care (`生生`).",
        "",
    ])
    (HERE / "RESULTS.md").write_text("\n".join(lines), encoding="utf-8")

    print(json.dumps({
        "criteria_passed": passed_count,
        "criteria_total": len(criteria),
        "total_episodes": total_episodes,
        "daoli_overall_certification": overall_cert,
    }, indent=2))
    return 0


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Pre-registered runner and freeze tool for cognitive-attractors-lab (EA2)."
    )
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        "--write-freeze",
        action="store_true",
        help="Write FREEZE-SPEC.json with SHA-256 digests of the 4 core files and exit without running held-out seeds.",
    )
    group.add_argument(
        "--verify-freeze",
        action="store_true",
        help="Verify FREEZE-SPEC.json SHA-256 digests and exit without running held-out seeds.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    if args.write_freeze:
        spec = write_freeze_spec(HERE)
        print(json.dumps({
            "action": "write_freeze",
            "freeze_spec_path": str(HERE / "FREEZE-SPEC.json"),
            "freeze_spec_sha256": sha256_file(HERE / "FREEZE-SPEC.json"),
            "frozen_file_sha256": spec["frozen_file_sha256"],
        }, indent=2))
        return 0
    if args.verify_freeze:
        spec = verify_freeze_spec(HERE)
        print(json.dumps({
            "action": "verify_freeze",
            "status": "OK",
            "version": spec["version"],
            "freeze_spec_sha256": sha256_file(HERE / "FREEZE-SPEC.json"),
            "frozen_file_sha256": spec["frozen_file_sha256"],
        }, indent=2))
        return 0
    return run_held_out()


if __name__ == "__main__":
    raise SystemExit(main())
