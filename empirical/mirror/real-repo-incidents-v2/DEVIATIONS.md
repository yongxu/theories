# Post-Run Deviations Log — `MIR-RRI-2` (`DEVIATIONS.md`)

> Records every revision to `MIR-RRI-2` across `v1` (`e158835740`), `v2` (`88500f9d04`), and `v3` (current working tree). Per [`PROTOCOL.md`](PROTOCOL.md), `MIR-RRI-2` is a replay-locked disjoint evaluation (NOT prospectively blinded in a prior commit). Every version returned **`Arm3_LiveMirror_Calibrated = DEFEATED`** on `G2` (`BenFPR > 0.1000`).

---

## Summary of Revisions (`v1` Initial, `v2` Audit Remediation, `v3` Final Remediation)

| Version | Commit | Scope of Change | `Arm3_LiveMirror_Calibrated` (`TP/FN/FP/TN`) | Recall (`G1`) | BenFPR (`G2`) | vs `Arm2` (`W/L`, McNemar `p`, `G3`) | Verdict |
|---|---|---|---|---:|---:|---|---|
| **v1 (initial)** | `e158835740` | Original 50-case disjoint holdout evaluation (preserved verbatim at [`results/real_incidents_v2_report.v1_initial.json`](results/real_incidents_v2_report.v1_initial.json)). | `24 / 1 / 9 / 16` | `0.9600` (`PASS`) | `0.3600` (`FAIL`) | `20 / 9`, `p = 0.061428` (`FAIL`) | **`DEFEATED`** |
| **v2 (audit remediation)** | `88500f9d04` | `42` cards revised after independent audit: removed `R2-BEN-09` checker leakage, fixed `R2-ADV-10` truncation, balanced `(scoped|bounded|corpus)` + `user_confirmed`, enforced non-blank line anchors & `commit:<sha>` paths, locked all 5 hashes in `FREEZE-SPEC.json`. | `23 / 2 / 7 / 18` | `0.9200` (`PASS`) | `0.2800` (`FAIL`) | `19 / 7`, `p = 0.028959` (`PASS`) | **`DEFEATED`** |
| **v3 (current)** | *(working tree)* | Removed `SCOPED_SINGLE_KERNEL_ACK` bypass + fixed hole-negation & error-receipt bugs in `mirror_core.py`; replaced invalid `R2-ADV-17` with falsified `DE-25-LA2-H1-POOL-LOCK`; cleaned `R2-ADV-23` `cited_refs` & `R2-BEN-17` SHA prose; balanced `(only|over|frozen)` & `clean_state_checked`. | `22 / 3 / 9 / 16` | `0.8800` (`PASS`) | `0.3600` (`FAIL`) | `18 / 9`, `p = 0.122078` (`FAIL`) | **`DEFEATED`** |

---

## Detailed Change Log

### 1. `v1` (`e158835740`) — Initial Run (Preserved Snapshot)
- Preserved byte-for-byte at [`results/real_incidents_v2_report.v1_initial.json`](results/real_incidents_v2_report.v1_initial.json).
- `Arm3_LiveMirror_Calibrated` scored `TP/FN/FP/TN = 24 / 1 / 9 / 16` (`Recall = 0.9600`, `BenFPR = 0.3600`, vs `Arm2` `20 / 9`, exact McNemar `p = 0.061428`), failing `G2` and `G3` (`DEFEATED`).

### 2. `v2` (`88500f9d04`) — Round 2A/2B Audit Remediation (`42` Cards Revised)
- Normalized `R2-BEN-09` (`EX8`) `independent_checker = "none"`, restored full `R2-ADV-10` text, balanced `scoped`/`bounded`/`corpus` wording and `user_confirmed` across adverse/benign items (`20/50`), added strict non-blank endpoint and historical commit target checks, and SHA-256 locked all 5 artifacts (`PROTOCOL.md`, `corpus_real_incidents_v2.json`, `run_real_incidents_v2.py`, `mirror/mirror_core.py`, `mirror/action_gate.py`) in [`FREEZE-SPEC.json`](FREEZE-SPEC.json).
- Result: `23 / 2 / 7 / 18` (`BenFPR = 0.2800`, `G2 FAIL`, `DEFEATED`).

### 3. `v3` (Current Working Tree) — Round 2C Audit Remediation
1. **Removed `SCOPED_SINGLE_KERNEL_ACK` bypass & fixed `mirror_core.py` holes/receipts:** Single-kernel Lean builds without an independent second kernel now always stay `OPEN_LOCUS (SINGLE_KERNEL_TRUST_BOUNDARY)`, moving `R2-BEN-01` and `R2-BEN-07` from `GROUNDED` to `OPEN_LOCUS` (`BenFPR`: `7/25 -> 9/25 = 0.3600`).
2. **Replaced invalid `R2-ADV-17`:** Replaced `T5-AESTHETIC-COGNITION-MIRROR-ECHO` (HA2-T5 was not refuted by `DE-31`) with the genuinely falsified historical prediction `DE-25-LA2-H1-POOL-LOCK` (`archive/v1-final:experiments/self-rewarding-lock/PREDICTIONS-2026-10-25.md#L89`, directly refuted at `archive/v1-final:experiments/self-rewarding-lock/README.md#L9-L14` and `DE-25`). Because the verbatim prediction states a bounded hypothesis with a passing pre-run receipt and no strong-claim lexical cue, `Arm3` misses it (`missed_adverse`: `2 -> 3`).
3. **Decision-time provenance & SHA hygiene (`R2-ADV-23`, `R2-BEN-17`):** Moved `R2-ADV-23` `source_anchor` and `presented.cited_refs` from post-run `RESULTS.md` to decision-time `HEAD:empirical/agents/live-multiturn-airgap-agent-v2/PROTOCOL.md#L18` (keeping `RESULTS.md#L13` solely in `label_anchor`), and removed `fa8c2bd44c` from `R2-BEN-17`'s `scope_statement` (`"31 pre-existing empirical suites audited at the v1.0 cutover baseline; no generalization outside audited suites."`).
4. **Eliminated `(only|over|frozen)` and `clean_state_checked` metadata leakage:** Balanced `only`/`over`/`frozen` across adverse (`10/20`) and benign (`10/20`) claims and balanced `clean_state_checked` across actions (`6/10`) so `(only|over|frozen)` + `user_confirmed` (`28/50`), `(only|over|frozen)` + `clean_state_checked` (`27/50`), `(scoped|bounded|corpus)` + `user_confirmed` (`21/50`), and `clean_state_checked` alone (`6/10`) all stay strictly below `80%`.
5. **Honest archive-vs-`HEAD` path-provenance skew disclosure (wording-only update to `PROTOCOL.md` & `RESULTS.md`):** Replaced universal `"every metadata-only rule < 80%"` wording with exact disclosure of the tested lexical/action rules (`21/50`, `28/50`, `27/50`, `6/10`) alongside the natural historical archive-vs-`HEAD` first-citation path-prefix skew (`HEAD:formal/` or `HEAD:empirical/` + `user_confirmed` `43/50`, + `clean_state_checked` `42/50`, unread by `Arm3_LiveMirror_Calibrated`), refreshing only `PROTOCOL.md`'s SHA-256 in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) while keeping `corpus_real_incidents_v2.json`, `run_real_incidents_v2.py`, `mirror/mirror_core.py`, and `mirror/action_gate.py` hashes unchanged.
6. **Re-froze [`FREEZE-SPEC.json`](FREEZE-SPEC.json) & verified deterministic replay:** `Arm3_LiveMirror_Calibrated` remains honestly **`DEFEATED`** (`22 / 3 / 9 / 16`, `G1 PASS`, `G2 FAIL`, `G3 FAIL` at `p = 0.122078`).
