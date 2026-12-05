#!/usr/bin/env python3
"""Run the PB-ST suite on killers + non-linear resilient inner functions; write results/pb_suite.json."""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE))

from instances import full_suite  # noqa: E402
from pb_trajectory import analyze_instance  # noqa: E402


def main(include_large: bool = True) -> None:
    t0 = time.time()
    reports = []
    for name, game, proto, f, g in full_suite(include_large=include_large):
        t1 = time.time()
        heavy = game.num_a <= 512
        rep = analyze_instance(name, game, proto, f, g, heavy_checks=heavy)
        rep["elapsed_sec"] = round(time.time() - t1, 2)
        reports.append(rep)
        ws = rep["walk_summary"]
        fb = rep["false_block_profile"]
        print(f"{name:38s} L={rep['protocol_leaves']:4d} D={rep['protocol_depth']:2d} "
              f"Fedge={fb['mean_edge_false_mass']:.4f} allpairs={fb['all_pairs_false_block_fraction']:.4f} "
              f"W1fb={ws['product']['false_block_leaf_rate']:.2f} W3forced={ws['as_dodge']['forced_as_violation_rate']:.2f} "
              f"W3fb={ws['as_dodge']['false_block_leaf_rate']:.2f} freeDodge={ws['free_dodge_rate']:.2f} "
              f"minimax={ws['worst_minimax_step_kl_bits']} excess={ws['worst_min_excess_bits']} "
              f"MI={ws['coupled']['max_cross_party_mi_bits']:.3f} rate2={ws['coupled']['rate2_all_ok']} "
              f"B1={rep['B1_literal_cover']['B1_holds']} "
              f"B2B3={rep.get('B2_B3', {}).get('ledger_exact')}/{rep.get('B2_B3', {}).get('rigidity_iff_violations')}"
              f"/{rep.get('B2_B3', {}).get('cs_exchange_violations')} "
              f"t={rep['elapsed_sec']}s", flush=True)
    out = {"schema": "krw2_o1st_pb_suite_v1", "elapsed_sec": round(time.time() - t0, 2), "reports": reports}
    (_HERE / "results" / "pb_suite.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main(include_large=("--small" not in sys.argv))
