# Protocol — `MIR-RRI-4-EMPIRICAL` (`empirical-receipt-audit-v1`)

> **Purpose:** Evaluate `mirror/empirical_receipt_verifier.py` (`audit_claim_unified`) on:
> 1. A **100%-disjoint fresh holdout** (`n = 24`: `12` benign + `12` adverse, programmatically verified `0` overlaps with `MIR-RRI-1`, `MIR-RRI-2`, and `MIR-RRI-3`).
> 2. A **clearly separated in-sample diagnostic** on `MIR-RRI-3`'s `8` `offline_replay` cases (`R3-BEN-16..20`, `R3-ADV-18..20`, tagged `IN_SAMPLE_DIAGNOSTIC_NOT_OUT_OF_SAMPLE`).
>
> **Pre-scoring freeze:** `FREEZE-SPEC.json` locks `PROTOCOL.md`, `corpus_empirical_v1.json`, `run_empirical_audit_v1.py`, and `mirror/empirical_receipt_verifier.py` BEFORE executing single-shot scoring.
> **Zero floats, zero bare `assert`s.** Exact `Fraction` arithmetic and exact two-sided McNemar `p`.
> **Honest limitation:** Holdout claims are author-constructed summaries anchored to real repository artifacts (not externally collected third-party incident reports), so results validate the deterministic routing & freeze-seal verification contract rather than open-world prose extraction.
