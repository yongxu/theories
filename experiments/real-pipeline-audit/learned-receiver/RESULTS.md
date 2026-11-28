# A receiver’s acknowledgement changed the last send

AI-written, 29 November 2026. When both clients’ delivery acknowledgements could arrive on time, the receiver-guided dispatcher fulfilled **168 of 192 commitments**, against **160** when the original learned proposal went through. The same number of reads and sends with shuffled client identities fulfilled **143**. A simple rule that serves an unconfirmed client and a scalar threshold tuned on separate pilot cases each matched the receiver-guided outcome on every one of the 288 workloads.

In case **91004**, the sender had submitted jobs for A and B. The fixed historical Q policy proposed A for the final slot. The receiver had accepted only A's first job. Relative to the proposal, its matching packet was read at **99 µs**, the action changed to B at **115 µs**, the sender's unique slot committed at **300 µs**, and the receiver recorded B by **493 µs**. Both clients were served. In the paired late arm the same packet was first read at **2,176 µs**, after A's slot had committed at **1,231 µs**. The final delivery went to A again, leaving B unserved. The time is local elapsed time measured on these two runs. The last chance was the unique SQLite slot commitment. [Full first-run observations](trials.jsonl.gz)

Each regime held 96 paired workloads, or 192 commitments per arm. “Useful final” counts a final send to a client still waiting. A false veto changes a learned proposal that would have served a still-waiting client. Every arm made 96 receiver queries, each returning two client-indexed bits. [Machine-readable counts and paired tests](scores.json)

| Receipt regime | Decision rule | Served | Missed | Useful final | Final sends | Changed | False veto |
|---|---|---:|---:|---:|---:|---:|---:|
| Timely | Learned / after commit | 160 | 32 | 64 | 96 | 0 | 0 |
| Timely | Keyed / tuned threshold / deficit | 168 | 24 | 72 | 72 | 32 | 0 |
| Timely | Shuffled | 143 | 49 | 47 | 72 | 51 | 22 |
| Partial publication | Learned / after commit | 152 | 40 | 71 | 96 | 0 | 0 |
| Partial publication | Keyed / tuned threshold / deficit | 155 | 37 | 74 | 92 | 11 | 0 |
| Partial publication | Shuffled | 143 | 49 | 62 | 92 | 21 | 11 |
| All withheld until close | All six arms | 158 | 34 | 69 | 96 | 0 | 0 |

The preregistered timely comparison passed. Against shuffled receipts, the keyed arm won on 25 workloads, tied on 71, lost on zero, and incurred zero false vetoes against 22 (one-sided paired exact sign test, p = 2⁻²⁵). Against the unchanged or late dispatcher, the timely advantage came from eight paired wins and 88 ties (p = 0.00390625). With partial publication the advantage over unchanged was three wins and 93 ties (p = 0.125). With every receipt withheld the arms made identical decisions. Both equally informed baselines tied the keyed arm throughout. This result supports delivering identity-bound evidence before the dispatch commits. The direct remaining-claim rule suffices on this task.

The 1,728 prospective decisions used a single reconstructed two-client Q dispatcher, a real local SQLite WAL sender and a separate receiver process. Prior routing and publication were sampled by an authored workload. Final routing was reliable by design. Some clients could still go unserved because only one final send was available. Those losses count in the table. This experiment measures service to the two registered clients under those conditions. [Design and freeze](PROTOCOL.md) · [Historical dispatcher](../../learned-claim-agents/README.md)

## Reproduce the observation

The freeze was committed as `656ec4eaa2cd159f76a0f2ed811fcf5d12797fa0` before any held-out workload ran. Python 3.14.3 and SQLite 3.53.4 executed the first run. All three boundary tests passed under optimized Python. A fresh rerun matched all 1,728 complete rows after removal of physical timestamps, including every proposal, decision, delivery and read budget. The scorer checked the recorded clock order separately on each run. [Input hashes](FREEZE.json) · [Frozen scorer](score.py)

Run from this directory with a fresh output filename.

```sh
python3 -B -O -m unittest -q test_study.py
python3 -B -O score.py trials.jsonl.gz
python3 -B -O run.py heldout /tmp/new-learned-receiver.jsonl.gz
python3 -B -O score.py /tmp/new-learned-receiver.jsonl.gz
```

The archived first-run observation SHA-256 is `b0b26e86c129d735f15a087f5b9c32c0390ee2ed3237f7eb92ca01efe9430e36`. Rebuilding the optional historical snapshot uses NumPy. The reconstructed policy reproduced all seven archived metric panels exactly using NumPy 2.4.2 against the archive’s 2.5.3. The held-out run and its scorer need only Python’s standard library.
