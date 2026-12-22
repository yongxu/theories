"""One-shot registration of shared-roots-code-v1. Scores nothing.

Writes FREEZE-SPEC.json with the sha256 of every code file, table, input list
and atlas file. Each text is pinned by blob id and sha256 in INPUTS.json and
checked here against the tag.
"""

import datetime
import hashlib
import json
import os
import platform
import sys

import numpy as np

import build_inputs as B
import run as RUN

OWN_FILES = ("PROTOCOL.md", "INPUTS.json", "build_inputs.py", "fold.tsv", "radicals.tsv",
             "reader.py", "freeze.py", "run.py", "test_shared_roots_code.py")


def main():
    if os.path.exists(RUN.FREEZE_PATH):
        sys.exit("FREEZE-SPEC.json already exists; registration is one-shot. Refusing to overwrite.")
    if os.path.exists(RUN.RESULTS_PATH):
        sys.exit("RESULTS already exist; cannot register after scoring.")
    if not B.tag_present():
        sys.exit("The tag %s is absent; cannot pin the inputs." % B.TAG)
    with open(os.path.join(B.HERE, "PROTOCOL.md"), encoding="utf-8") as fh:
        if "{{" in fh.read():
            sys.exit("PROTOCOL.md still has a placeholder.")
    atlas = [os.path.relpath(p, B.REPO) for p in B.atlas_files()]
    if B.git("status", "--porcelain", "--", *atlas).strip():
        sys.exit("The atlas differs from HEAD; freeze takes it at HEAD, unedited.")
    with open(B.INPUTS_PATH, encoding="utf-8") as fh:
        inputs = json.load(fh)["inputs"]
    for entry in inputs:
        if hashlib.sha256(B.cat_blob(entry["blob"])).hexdigest() != entry["sha256"]:
            sys.exit("sha256 mismatch: " + entry["path"])
    files = [os.path.relpath(os.path.join(B.HERE, n), B.REPO) for n in OWN_FILES] + atlas
    files.append(os.path.relpath(B.KANGXI_SPEC, B.REPO))
    spec = {
        "experiment_id": "shared-roots-code-v1",
        "registration_kind": (
            "PRE-ANALYSIS REGISTRATION ON PUBLIC TEXTS the project had already read. Not blind. "
            "Frequency counts, coverage, S1 position counts and overlap were seen before this file "
            "was written; arms were scored on synthetic text only, never on real text."
        ),
        "frozen_at_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "atlas_commit": B.git("rev-parse", "HEAD").decode().strip(),
        "python": platform.python_version(),
        "numpy": np.__version__,
        "params": RUN.PARAMS,
        "deal_seeds": {
            name: "PCG64(%d + i), i = 0..%d" % (RUN.PARAMS["seeds"][name], RUN.PARAMS["deals"] - 1)
            for name in ("dyn", "fam", "R")
        },
        "claims": {
            "A": "S1, H1 and H2: (1 + deals at least as good as W)/1000 <= 0.005; W costs less than no groups; "
                 "W saves >= 0.5% of the median deal's bits",
            "B": "S1, H1 and H2: W costs at most 0.1% more than L, the learned groups whose number TUNE chose",
            "outcome_rule": (
                "For each of W_dyn and W_fam. NO SIGNAL: the rank or the comparison with no groups fails on a set. "
                "TRACE: both hold on both sets, the 0.5% saving does not. SIGNAL, BELOW LEARNED: A holds, B does not. "
                "SIGNAL, LEVEL WITH LEARNED: A and B hold. The outcome of the test is the better of the two."
            ),
            "manifest_word": {"SIGNAL, LEVEL WITH LEARNED": "PASS", "SIGNAL, BELOW LEARNED": "MIXED", "TRACE": "DEFEATED",
                              "NO SIGNAL": "DEFEATED"},
            "reported_only": ["H3", "TUNE", "cost", "A1", "A2", "A3", "A4 (radicals)", "A6", "A7", "A8", "L_same_size",
                              "bootstrap intervals", "distinct pairs"],
        },
        "sha256": {rel: RUN.sha256_file(os.path.join(B.REPO, rel)) for rel in files},
    }
    with open(RUN.FREEZE_PATH, "x", encoding="utf-8") as fh:
        json.dump(spec, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    print("wrote", RUN.FREEZE_PATH)
    print("sha256(FREEZE-SPEC.json) =", RUN.sha256_file(RUN.FREEZE_PATH))


if __name__ == "__main__":
    main()
