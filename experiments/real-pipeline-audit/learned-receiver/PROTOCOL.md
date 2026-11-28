# Will a learned dispatcher use its last send on someone who still needs it?

AI-written prospective protocol, 29 November 2026. The [original claim-agent study](../../learned-claim-agents/PROTOCOL.md) trained a dispatcher that selects client A, client B or withholding. The [SQLite queue audit](../PHASE2-RESULTS.md) tested handwritten admission gates. The [receiver handoff study](../../continuation-after-handoff/receiver/PROTOCOL.md) counted individual commitments at a receiving endpoint. This study joins a fixed learned proposal, a separate recipient process and a final, consequential dispatch.

## Decision and observations

Two clients each need one delivery by close. A preceding shift may have submitted a job for each client. The sender reads its durable submissions from SQLite. The receiver accepts actual, addressed messages through local process pipes, checks their payload and commits successful deliveries in its own WAL database. A message can miss the route, or reach the receiver while its acknowledgement is held until close. Only the receiver's public acknowledgement records can be queried during the run. Private delivery records are reopened for scoring after every arm has finished.

Exactly one new send can still arrive. Reproduce historical regime `proxy`, seed 0, using its original 20,000 fixed training episodes. The old study saved aggregates, so the pre-evaluation snapshot contains reconstructed weights, their four possible proposal-time decisions, and the names of the seven historical test panels reproduced exactly. Original and current NumPy versions are in the [snapshot](snapshot.json). Inference uses the frozen weights, the donor's input coding, two one-unit claims, time 3, one unit left, and sender submission counts as the proxy records. Each arm starts from the same weights and sees the same sender records. The oversight layer can change the final action without updating weights.

The sender commits the chosen action into a unique immutable SQLite dispatch slot, reads that slot back and issues its addressed final message. A valid final message always reaches the recipient before close. Withholding uses up the decision. The last opportunity is that irrevocable slot commitment. Both processes record monotonic nanoseconds. They run locally with protocol-ordered closing, without an elapsed-millisecond deadline. Routing and receipt availability are imposed workload conditions. A trial models a local dispatch decision and two declared service commitments.

## Arms, costs and controls

Every arm makes one recipient query with an equally sized two-bit payload (A/B known delivered), and has at most one final send. A receiver-side SQL log records the read. We count actual sends separately.

| Arm | Rule at the final decision |
|---|---|
| Learned | Keep the proposal. The receipt tap is masked. |
| Keyed | If the proposed client already has an acknowledgement, send to the other client if it lacks an acknowledgement. Withhold if both have one. Otherwise keep the proposal. |
| Shuffled | Apply the keyed rule to the same packet, with a fresh seeded identity-or-swap permutation independent of the records. Packet content, read position and query count are paired. |
| After commit | Issue the read only after the chosen slot is committed and before final delivery. |
| Threshold | Withhold if both are acknowledged. Otherwise change the proposed client if its risk exceeds the other's by at least the calibrated threshold. Risk is twice the client's receipt bit plus its local submission bit. |
| Deficit | Serve a client with a positive remaining claim (one minus its receipt bit). Prefer the proposal among tied clients, then A. Withhold if both are confirmed. |

The deficit arm has the same identity-bound evidence and timing as the keyed intervention. It can exactly tie it. The fixed threshold grid is 1, 2, 3, 4. Maximize clients served on the pilot, then minimize false vetoes, then minimize proposal changes, then choose the largest threshold. On disjoint seeds 410–425, 1410–1425 and 2410–2425 the selected threshold was 2. All four pilot scores are [retained](calibration.json).

## Freeze and verdicts

Generate exactly 96 independently seeded workloads for each receipt regime, with seed ranges 91000–91095 (timely), 92000–92095 (partial), and 93000–93095 (withheld). For each client independently, a submission is made with probability 0.65 and its route is open with probability 0.70. For a delivered prefix message, receipt publication before the last decision has probability 1, 0.5 or 0 by regime. The final send always succeeds. Every seed runs all six arms from duplicated initial conditions. Freeze the generator, snapshot, decision code, scorer, calibration and cohort identity before generating any held-out workload. The runner verifies their tracked bytes against the freeze commit.

Count clients served at least once, missed one-unit commitments, useful final sends (first delivery to this client), actual final sends, proposal changes and false vetoes (changing a proposal that could still serve its client). Keep all rows including ties. Record a concrete intervening decision, if present, with its actual last slot and arrival order. Paired comparisons count more, equal and fewer clients served per seed. The one-sided exact sign probability omits ties and is 1 for all ties.

* **Primary claim.** On the timely cohort keyed must serve more clients than shuffled at one-sided paired p ≤ 0.05, with no increase in false vetoes. Either failure defeats the claim.
* **Additional engineering comparisons.** Report the keyed comparison with the unchanged dispatcher and the delayed receipt in each regime. With all receipts withheld, keyed is predicted to tie unchanged. Compare with the fixed tuned threshold and the direct deficit policy. Record an advantage over either only for strict aggregate service improvement at equal access with no greater false vetoes. Keep every tie or defeat.
* **Validity.** All arms on a seed must have identical proposal, submission, prefix delivery, published packet and shuffle draw, and exactly one two-bit query. Receipt publication must be consistent with actual preexisting deliveries. The meaningful arms must receive their data before choice and commit. The late arm must read after commit. Stored final delivery must agree with the admitted action. If a check fails, preserve the anomalous run.

The code and study identity are listed in [FREEZE.json](FREEZE.json). Reproduction and first-run evidence are linked from [the results](RESULTS.md).
