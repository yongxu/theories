# Results: P2 Co-Evolving Two-Pool OS-Pipe Discovery & Lease Falsifier

- **Prediction SHA-256:** `6509e0fc4e6a419792c0c7f798c4dc5795e63e599b6e435d78d97100cb4c0dfe`
- **CPU Time:** `0.0306s` (32 seeds × 4 co-evolution rounds, real anonymous `os.pipe`)
- **Overall Pre-Registered Verdict:** `ALL PASSED (5/5)`

| Check / Metric | Observed Result | Verdict |
|---|---:|---|
| `P2-1` Pairwise alias accuracy (`pulse_probe`) | `1920/1920` (`1.0000`) | `PASS` |
| `P2-2` Stable lease false admissions / lost capabilities / pipe executions | `0` / `0` / `992/992` | `PASS` |
| `P2-3` Broken lease post-probe rewire failures | `640/640` (`1.0000`) | `PASS` |
| `P2-4` Naive no-alias false admissions | `160/2432` | `PASS` |
| `P2-5` Seeds unlocking new 3-job joint capability under co-evolution | `32/32` | `PASS` |
