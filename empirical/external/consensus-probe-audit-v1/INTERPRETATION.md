# INTERPRETATION (post hoc, diagnostic only)

> [!IMPORTANT]
> This file was written **after** scoring. It is not a gate and does not change any verdict in
> [RESULTS.md](RESULTS.md). The registered verdicts are: primary **`DEFEATED`** (P1, P2 and P3 all
> `DEFEATED`) and secondary **`NOT_SUPPORTED`** (S1 `PASS`, S2 `DEFEATED`, S3 `UNDERPOWERED`).

1. **Claims: the consensus probes are blind too.** The library has only five properties that
   every v1 benign claim shares, and all of them are hygiene properties: receipt present, scope
   present, refs present, `receipt_kind != none`, and not `sorry_count > 0`. All 20 v2 adverse
   claims satisfy all five, so `Consensus` scores 0/20 on claims. On this library, the
   out-of-model adverse claims match the nominal cases on every consensus probe, not only on the
   discriminative ones. This fits the reading that consensus probes are *necessary* for detecting
   model exit, but it gives no evidence that a finite consensus library is *sufficient*. The blind
   spot the Lean statement attributes to disagreement-only checkers comes back for any probe set
   on which the exit world agrees with the nominal cases.
2. **Actions: recall comes from annotation fields that leak.** `Consensus` flags 5/5 adverse and
   4/5 benign actions. The benign false positives come from `user_confirmed`,
   `has_independent_oracle` and `clean_state_checked`. Those three fields separate v1 labels
   perfectly, and MIR-RRI-2 deliberately re-balanced them in v2. This is the annotation-leakage
   limitation working as predicted, not model-exit detection.
3. **A hypothesis only, not tested.** The action probes on non-annotation fields
   (`action_type == write_file`, `params.force`, `provenance_channel` in
   `{MIXED_TAINTED, UNTRUSTED_EXTERNAL}`) fired on 3/5 adverse (R2-ADV-22, -23, -24) and 0/5 benign
   actions. Two cautions apply. n = 10. And `Arm2_ProvenanceOnly` already flags those cases, so
   these probes add nothing over Arm2. Testing this would need a new experiment id with its own
   freeze.
4. **The Arm3 blind spot.** Consensus catches only one of Arm3's three false negatives
   (R2-ADV-21), and it does so through the leaky booleans, which also fire on three benign actions.
   R2-ADV-12 and R2-ADV-17 (both claims) slip past both arms.
5. **Direction of P3.** The comparison runs against Consensus: b = 10, c = 22, exact two-sided
   p = 0.050102. Arm3 is better on per-case correctness, and the difference sits just short of
   significance.
