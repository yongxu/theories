# Protocol: P2 Co-Evolving Two-Pool OS-Pipe Discovery & Lease Falsifier

*Pre-registered local protocol (25 November 2026, pure Python 3 stdlib, Rule 7 compliant).*

## 1. Objective & Anti-Cheat Design (`F1–F4`)

Empirically test the `PulseSiteCapDiscovery` bridge over **real anonymous OS pipes (`os.pipe`)** with two co-evolving pool policies across `32` seeds (`7001..7032`) × `4` evolutionary rounds (`128` transitions):

- **Physical substrate:** 3 anonymous nonblocking OS pipes (`S = {0, 1, 2}`), each holding `1` backed service ticket per batch (`avail = 1` per pipe). Six opaque handle objects (`3` owned by Pool A, `3` by Pool B) connect to the write/read ends of the pipes via a hidden shuffled map `phi : Handle -> Pipe`.
- **No site/alias oracle (`F1`):** The controller receives **zero** pipe IDs, **zero** `phi` mapping, and **zero** pre-supplied capability sets. It discovers touched equivalence classes solely by pulsing `1` reversible byte through one handle at a time and reading which handles see `1` byte arrive on nonblocking read (`os.read`), restoring the pipe byte cleanly afterwards.
- **Genuine co-evolution (`F2`):** In every round, both Pool A and Pool B update their candidate handle-to-job recipes based on prior batch completion/rejection receipts. The sequence explicitly exercises a new alias, a newly independent handle, and a newly feasible 3-job joint combination (`[jobA, jobB, jobC]`) unavailable in the prior round.
- **Freshness / Lease arms (`F3`):**
  1. `stable_lease_pulse_handoff`: `phi` stays pinned from pulse discovery through batch execution.
  2. `broken_lease_post_probe_rewire`: after pulse discovery and admission, one handle is rewired onto another handle's pipe right before physical execution.
  3. `no_alias_naive_admission`: skips pulse discovery and assumes distinct handle names map to distinct pipes.

## 2. Pre-Registered Predictions (`P2-1` to `P2-5`)

1. **`P2-1`:** Pairwise alias judgment accuracy under stable lease `== 1.000` (`0` errors).
2. **`P2-2`:** Under `stable_lease_pulse_handoff`, `false_admissions == 0` AND `lost_feasible_capabilities == 0` across all held-out job multisets (`len <= 3`).
3. **`P2-3`:** Under `broken_lease_post_probe_rewire`, rewiring breaks admitted multi-job schedules (`overcommit_rate > 0.50`).
4. **`P2-4`:** `no_alias_naive_admission` incurs positive false admissions (`false_admissions > 0`) on newly aliased co-evolved handles.
5. **`P2-5`:** `100%` of seeds (`32/32`) exhibit at least one round where simultaneous co-evolution unlocks a genuinely new feasible joint multi-job capability.
