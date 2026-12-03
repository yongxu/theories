#!/usr/bin/env python3
"""Verify the complete historical EA2 v1.0.0 release before running frozen code."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MANIFEST_SHA256 = "dc1f38206fe62bd47fa502a986fafac3166dc07446beaecbc3926515d58472dd"
EXPECTED_FIELDS = {
    "schema_version": 1,
    "lab": "cognitive-attractors-lab",
    "row": "EA2",
    "version": "1.0.0",
    "frozen_utc": "2026-12-03T09:21:29Z",
    "n_per_arm": 80,
    "arms_total": 17,
    "total_episodes": 1360
}
SOURCE_HASHES = {
    "PROTOCOL.md": "a6766f43d3befa1a9bdb3690f9fe89efde9adf8319eb427ae6f54832cd68891a",
    "sim_engine.py": "63ff9fdb0824e86ffde3d2f10d09be1daabdfda98ca64520f15dbfde07954b2c",
    "run_lab.py": "53557128b2982290bfb29016ae4321151f312e24f3d7bc398a666f9c02449451",
    "test_cognitive_attractors_lab.py": "b497714fe5dee7330015596a7c11a2900d63f1bb914baff2fffe04ccf71fa31f"
}
CRITERIA = [
    "H-C1-1: LiveJoySufficiency surv >= 0.95 & headroom >= 0.20 vs CravingRatchet surv <= 0.10 (p < 1e-10) and HedonicNeutralTrap surv >= 0.85 & headroom <= 0.06 (paired headroom win >= 0.95, p < 1e-10)",
    "H-C1-2 (WALL-C1): WALL_C1_UnbufferedGenerosity collapse >= 0.85 (p < 1e-10 vs LiveJoySufficiency)",
    "H-C2-1: BenignEmulation both_surv >= 0.95 vs MaliciousEnvySabotage <= 0.10 (p < 1e-10) and RedQueenPositionalRace <= 0.10 (p < 1e-10) with mean_abs_rank_gap <= 0.05",
    "H-C2-2 (WALL-C2): WALL_C2_UnboundedEmulationBurn collapse >= 0.85 (p < 1e-10 vs BenignEmulation)",
    "H-C3-1: CalibratedFirstOrderToM surv >= 0.95 & match_rate >= 0.85 vs EgocentricZeroOrderToM <= 0.10 (p < 1e-10) and OverthinkingHighDepthToM <= 0.10 (p < 1e-10)",
    "H-C3-2 (WALL-C3): WALL_C3_DeceptivePartnerSignal collapse >= 0.90 (p < 1e-10 vs CalibratedFirstOrderToM)",
    "H-C4-1: RealityAnchoredOpenInquiry surv >= 0.95, mean_final_suspicion <= 0.15 & H0 Ville FPR <= 0.05 vs SelfSealingParanoiaSpiral surv <= 0.05 & mean_max_suspicion >= 8.0 (p < 1e-10)",
    "H-C4-2 (Firewall 2): MachiavellianToMExploiter & CareAnchoredToMPartner identical tom_accuracy == 1.0 & ego_surv >= 0.95, yet Machiavellian partner_collapse >= 0.95 vs CareAnchored partner_surv >= 0.95 (p < 1e-10)",
    "H-C4-3 (WALL-C4): WALL_C4_RecklessOverInterrogation collapse >= 0.90 (p < 1e-10 vs RealityAnchoredOpenInquiry)",
    "H-C4-4 (Firewall 1): tools/daoli.py audit-trajectory overall_certification == NEVER_CERTIFIED_BY_FINITE_LOGS across all 17 collapse-bearing streams"
]

BLOCK_STARTS = {"C1_start": 91101, "C2_start": 92101, "C3_start": 93101, "C4_start": 94101}
DEV_KEY = "dev_unit_test_seeds_disjoint"


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def verify_freeze_manifest(directory: Path = HERE) -> dict:
    raw = (directory / "FREEZE-SPEC.json").read_bytes()
    spec = json.loads(raw)
    keys = set(EXPECTED_FIELDS) | {"seeds", "pre_registered_criteria", "frozen_file_sha256"}
    require(isinstance(spec, dict) and set(spec) == keys, "Unexpected manifest schema")
    for field, expected in EXPECTED_FIELDS.items():
        actual = spec[field]
        require(type(actual) is type(expected) and actual == expected, f"Mismatch in {field}")

    seeds = spec["seeds"]
    require(isinstance(seeds, dict) and set(seeds) == set(BLOCK_STARTS) | {DEV_KEY}, "Unexpected seed schema")
    dev = seeds[DEV_KEY]
    require(dev == list(range(1, 6)) and all(type(s) is int for s in dev), "Incorrect development seeds")
    seen = set(dev)
    for key in BLOCK_STARTS:
        start = seeds[key]
        require(type(start) is int, f"Invalid start for {key}")
        block = range(start, start + spec["n_per_arm"])
        require(seen.isdisjoint(block), f"Seed overlap in {key}")
        seen.update(block)
    for key, start in BLOCK_STARTS.items():
        require(seeds[key] == start, f"Incorrect seed block {key}")

    require(spec["pre_registered_criteria"] == CRITERIA, "Criterion definitions differ from v1.0.0")
    require(spec["frozen_file_sha256"] == SOURCE_HASHES, "Source hash inventory differs from v1.0.0")
    for name, expected in SOURCE_HASHES.items():
        actual = hashlib.sha256((directory / name).read_bytes()).hexdigest()
        require(actual == expected, f"Source hash mismatch for {name}")
    require(hashlib.sha256(raw).hexdigest() == MANIFEST_SHA256, "Pinned manifest digest mismatch")
    results = json.loads((directory / "results.json").read_bytes())
    require(results.get("freeze_spec_sha256") == MANIFEST_SHA256, "Results manifest digest mismatch")
    return spec


if __name__ == "__main__":
    verify_freeze_manifest()
    print(f"EA2 v1.0.0 manifest, four frozen sources and results binding verified ({MANIFEST_SHA256})")
