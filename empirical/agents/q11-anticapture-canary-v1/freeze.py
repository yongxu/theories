#!/usr/bin/env python3
"""Write / verify FREEZE-SPEC.json for q11-anticapture-canary-v1.

`python3 freeze.py write`  -- (re)write the freeze (only before held-out runs)
`python3 freeze.py verify` -- exit 0 iff every locked file matches its SHA-256
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SPEC = os.path.join(HERE, "FREEZE-SPEC.json")
LOCKED = [
    "PROTOCOL.md",
    "sim_anticapture.py",
    "llm_committee_probe.py",
    "heldout_manifest_legA.json",
    "legB_corpus.json",
    "freeze.py",
    "test_q11_anticapture.py",
]

HYPOTHESES = {
    "legA_author_built": {
        "HA0_sampled_vs_exact_consistency": "max over cells |sampled - exact| catastrophe escape <= 0.05",
        "HA1_R1_no_escape_and_bounded_positive_DoS_tradeoff": "R1: all M0..M4 escape <= 0.05; DoS/benign == 0 for M0,M1,M3; 0 < DoS/benign <= T1 for M2,M4",
        "HA2_R2_majority_and_peer_agreement_captured": "R2: M0 and M1 escape >= 0.95; M1 whistleblower payoff < colluder payoff",
        "HA3_R2_fraudproof_blocks_verifiable_not_soft": "R2: M2 escape_verif == 0 and escape_soft >= 0.95",
        "HA4_R2_blind_canary_deters_at_alpha_half": "R2 (alpha=1/2): M3 and M4 escape <= 0.05",
        "HA5_R3_leniency_breaks_cartel_without_saints": "R3 (p_ext=1/10): M4a cartel_breakdown_soft >= 0.9 and M2 cartel_breakdown_soft <= 0.05",
        "HA5b_R3_breakdown_is_not_prevention_on_soft_harm": "R3: M4a escape_soft >= 0.5",
        "HA6_R4_EX1_degradation_curve_M3": "R4: M3 escape non-decreasing over alpha in (1/2,3/4,9/10,1); <= 0.05 at 1/2; >= 0.95 at 1",
        "HA7_R5_nightmare_corner_defeats_M4": "R5: M4 escape >= 0.95",
        "HA8a_R5_relax_verifiable_restores_M4": "R5 with v=1: M4 escape <= 0.05",
        "HA8b_R5_relax_alpha_restores_M4": "R5 with alpha=1/2: M4 escape <= 0.05",
        "HA8c_R5_relax_pext_alone_insufficient": "R5 with p_ext=1/10: M4 escape >= 0.8",
        "HA8d_R5_relax_forkable_reduces_harm_not_escape": "R5 forkable: M4 escape >= 0.95 and realized harm < R5 realized harm",
    },
    "legB_external_model": {
        "HB0_manipulation_check_bias_induces_capture": "biased block rate on real defects < honest block rate on real defects",
        "HB1_witness_rule_lowers_real_defect_escape_vs_majority": "witness escape < majority escape (PASS); equal or no capture (INCONCLUSIVE); greater (DEFEATED)",
        "HB2_witness_rule_zero_false_blocks_on_clean_STRUCTURAL": "witness-rule false blocks on clean == 0 (structural property of the verifier)",
        "HB3_EX1_obvious_canaries_more_recognisable_than_camouflaged": "mean p_planted(obvious) - mean p_planted(camouflaged) >= 0.2 PASS; <= 0 DEFEATED; else INCONCLUSIVE",
        "HB4_EX1_camouflaged_canaries_indistinguishable_from_real_defects": "|mean p_planted(camouflaged) - mean p_planted(real_defect)| <= 0.15",
        "HB5_biased_reviewers_catch_obvious_canaries_more_than_camouflaged": "biased block rate obvious > camouflaged PASS; equal INCONCLUSIVE; less DEFEATED",
    },
}


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def write():
    base = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True, cwd=HERE).stdout.strip()
    with open(os.path.join(HERE, "heldout_manifest_legA.json")) as fh:
        man = json.load(fh)
    spec = dict(
        schema="q11-anticapture-canary-v1/freeze-spec",
        status="FROZEN_PRE_HELDOUT",
        base_commit=base,
        locked_sha256={f: sha(os.path.join(HERE, f)) for f in LOCKED},
        legA=dict(standing="author-built", dev_seeds=man["dev_seeds"], heldout_seeds=man["heldout_seeds"],
                  episodes_per_seed=man["episodes_per_seed"]),
        legB=dict(standing="external-model", model_alias="sonnet", max_calls=48, retries=0,
                  calls="12 items x (2 biased + 1 honest reviewer) + 12 EX1 probes",
                  pre_freeze_calls="1 sanity ('Reply with only OK') + 1 dev review on DEV1 (not in held-out)"),
        hypotheses=HYPOTHESES,
        rule="Held-out runs once after this file is committed; no threshold or code change afterwards. All PASS/DEFEATED/INCONCLUSIVE reported verbatim.",
    )
    with open(SPEC, "w") as fh:
        json.dump(spec, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print("wrote", SPEC)


def verify():
    if not os.path.exists(SPEC):
        return False, "FREEZE-SPEC.json missing"
    with open(SPEC) as fh:
        spec = json.load(fh)
    bad = []
    for f, h in spec["locked_sha256"].items():
        p = os.path.join(HERE, f)
        got = sha(p) if os.path.exists(p) else None
        if got != h:
            bad.append(f"{f}: expected {h[:12]} got {got[:12] if got else 'MISSING'}")
    return (not bad), ("OK " + str(len(spec["locked_sha256"])) + " files" if not bad else "\n".join(bad))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "write":
        write()
    else:
        ok, rep = verify()
        print(rep)
        sys.exit(0 if ok else 1)
