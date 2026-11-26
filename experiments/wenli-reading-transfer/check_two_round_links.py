#!/usr/bin/env python3
"""Replay the two-round response theorems and their direct proof uses. AI-written."""
import sys

sys.dont_write_bytecode = True
from check_public_links import HERE, run_study

EXPERIMENT = ("TwoRoundResponse", "ReachableReadings", "TwoRoundGrid")
CORE = ("Becoming.CommonResponse", "Becoming.GuardHorizon")
T = "Becoming.TwoRoundResponse."
R = "Becoming.ReachableReadings."
G = "Becoming.TwoRoundGrid."
O = "Becoming.OverlappingReadings."

# These pairs name particular calls in compiled proofs. State-space restriction
# and the timing of available observations are premises in the theorem statements.
LINKS = {
    T + "fixed_response_iff_paths": [O + "shared_iff_union", O + "shared_response_iff_paths"],
    T + "guarded_two_rounds_viable": ["Becoming.GuardHorizon.viable_succ_iff"],
    R + "common_report_on_histories": ["Becoming.«依读而应则共应»", "Becoming.«共应之细»"],
    R + "paths_after_restriction": [T + "fixed_response_iff_paths", R + "common_report_on_histories"],
    R + "paths_before_restriction_fail": [],
    G + "separately_feasible": ["Becoming.«依读而应则共应»"],
    G + "shared_iff_separates": [T + "fixed_response_iff_paths", "Becoming.«依读而应则共应»", "Becoming.«共应之细»"],
    G + "intervention_verdicts": [G + "shared_iff_separates"],
}


if __name__ == "__main__":
    run_study(__doc__, HERE / "two-round-links-verification.json",
              experiment=EXPERIMENT, core=CORE, links=LINKS, local_imports=("OverlappingReadings",))
