"""Reproduce exploratory scaling diagnostics on separate seeds, after the Git freeze."""
import json
from pathlib import Path
from statistics import mean

import sim_engine as eng


def c1_row(seeds, size, flips):
    config = eng.C1Config(n_vars=size, max_flips=flips)
    episodes = [eng.run_c1_episode(seed, config) for seed in seeds]
    return {"variables": size, "flips": flips, "episodes": len(seeds), **{
        label: sum(ep[arm][key] for ep in episodes) for label, arm, key in (
            ("funnel_solved", "C1_FoldingFunnel", "solved"), ("2sat_solved", "C1_2SAT_LinearInterface", "solved"),
            ("3sat_solved", "C1_Random3SAT_PhaseTransition", "solved"),
            ("xor_local_solved", "C1_WALL_WhiteBoxShortcut", "local_solved"),
            ("xor_gf2_solved", "C1_WALL_WhiteBoxShortcut", "whitebox_solved"))}}


def c1_parity_control(seeds):
    config = eng.C1Config()
    consistent = 0
    for seed in seeds:
        _, clauses, _ = eng.generate_c1_quiet_planted_3sat(seed, config)
        equations = [(tuple(index for index, _ in clause), 1 ^ (sum(not sign for _, sign in clause) % 2))
                     for clause in clauses]
        consistent += eng.solve_gf2_gaussian(config.n_vars, equations)[0]
    return {"episodes": len(seeds), "3sat_odd_parity_system_consistent": consistent}


def c2_row(seeds, depth):
    episodes = [eng.run_c2_episode(seed, eng.C2Config(full_rounds=depth)) for seed in seeds]
    opaque = [ep["C2_ZeroEntropyScrambled"] for ep in episodes]
    return {"rounds": depth, "episodes": len(seeds), "black_box_inverted": sum(ep["inverted"] for ep in opaque),
            "modular_inverted": sum(ep["C2_ModularPassThrough"]["inverted"] for ep in episodes),
            "mean_max_bit_mi_bits": mean(ep["max_bit_mi_bits"] for ep in opaque),
            "mean_max_abs_corr": mean(ep["max_abs_bit_corr"] for ep in opaque)}


def c3_row(seeds, probes):
    episodes = [eng.run_c3_episode(seed, eng.C3Config(blackbox_probes=probes)) for seed in seeds]
    domain = 65536
    return {"probes": probes, "trojans": sum(ep["has_trojan"] for ep in episodes), "episodes": len(seeds),
            "black_box_hits": sum(ep["C3_PostHocLosslessBlackBoxAudit"]["tp"] for ep in episodes),
            "construction_verified": sum(ep["C3_ConstructionTimeInterfaceAudit"]["verified_witness"] for ep in episodes),
            "construction_false_positives": sum(ep["C3_ConstructionTimeInterfaceAudit"]["fp"] for ep in episodes),
            "uniform_reference_hit_probability": probes * (2 * domain - probes - 1) / (domain * (domain - 1))}


def main():
    c1_seeds, c2_seeds, c3_seeds = range(91101, 91141), range(91201, 91241), range(91301, 91381)
    tables = {
        "C1 scale and effort (91101–91140)": [c1_row(c1_seeds, size, flips) for size, flips in
                                               [(size, 400) for size in (32, 48, 64, 80, 100)] + [(80, 1000), (80, 4000)]],
        "C1 odd-parity attribution (91101–91140)": [c1_parity_control(c1_seeds)],
        "C2 depth (91201–91240)": [c2_row(c2_seeds, depth) for depth in (1, 2, 3, 4, 6, 8)],
        "C3 probes (91301–91380)": [c3_row(c3_seeds, probes) for probes in (64, 256, 512, 2048, 8192)],
    }
    folder = Path(__file__).resolve().parent
    (folder / "posthoc_diagnostics.json").write_text(json.dumps({"version": "2.0.0", "tables": tables}, indent=2) + "\n")
    lines = ["# Exploratory scaling diagnostics (v2.0.0)", "",
             "Counts are per seed; C1 counts solves. C2 samples inputs without replacement; these seeded tables do not establish pseudorandomness.",
             "C3's hypergeometric column is a uniform-without-replacement reference, not the hit probability of the mixed Hamming-neighbor probes."]
    for title, rows in tables.items():
        lines.extend(["", "## " + title, "", "| " + " | ".join(rows[0]) + " |", "|" + "---|" * len(rows[0])])
        lines.extend("| " + " | ".join(map(str, row.values())) + " |" for row in rows)
    (folder / "POSTHOC-DIAGNOSTICS.md").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
