# Row WD: what the batch does with this payload

*AI-written, 30 November 2026. The payload branch is `claude/wisdom-domains-20261129`.*

**On the branch already:**
- Seven core modules under `Becoming/`: `RuinAndTime`, `JudgingTogether`, `ArrowAggregation`, `Reversal`, `Measure`, `PairForgiveness` and `PassingOn`. All are `Init` only, new leaves, and edit no existing module.
- Their registration: seven root imports in `Becoming.lean`, seven names in `check_becoming.py`'s `CORE` before the root, seven `README.md` rows, seven `regions.json` entries, and the architecture counts at main + 7 (481 closure, 460 core).
- This folder.

**Checked:** one joint scratch build of the seven against main's tree ([`joint-scratch-build.json`](joint-scratch-build.json)): `unclean` empty, every axiom report empty, 133 theorems and 237 declarations. Each lane froze an enumeration before building and passed it. Each lane also had one independent read by another model, then a fix pass applying its findings ([`lanes/`](lanes/), each with `FINDINGS.md` and `FIX.md`). Nothing else was run: no core run, gate, render or full suite.

**Left to the batch, in order:**
1. The core run with the seven modules, the package receipts, then `tools/research/proof_uses.py`.
2. **Install the seven records.** Copy `lanes/<lane>/record-draft.json` to `theories/becoming/results/records/<id>.json`, set `status` to `recorded-checked`, and bind the proofs to the receipt:

   | Lane | Record id |
   |---|---|
   | WD1 | `mean-and-typical-growth-on-a-course` |
   | WD2 | `odd-jury-error` |
   | WD2b | `arrow-aggregation` |
   | WD3 | `when-success-spends-its-reserve` |
   | WD4 | `stopping-at-a-peak-of-intake` |
   | WD5 | `mutual-giving-after-a-breach` |
   | WD6 | `best-skill-under-independent-copying` |

3. **Home paragraphs**, from `lanes/<lane>/HOME-draft.txt`:

   | Lane | Where the paragraph goes |
   |---|---|
   | WD1 | 03, beside `#r-typicality-by-counting`; linked from 04 `#blind-selection` and 05 `#optimum-cases` |
   | WD2, WD2b | 05, beside `#r-a-pool-read-by-its-majority` |
   | WD3 | 02, beside `#r-where-a-run-turns` |
   | WD4 | 02, beside `#r-a-need-with-a-cap`; its first sentence is appended to that paragraph |
   | WD5 | 05, `#giving-waits` |
   | WD6 | 04, `#drift`, linked from `#passing-and-transmission` |

4. **The old "not represented" lines.** Five places still say that forgiveness with a probability is not represented: `PairChance.lean` lines 36–37, the chance record (79, 113), the window record (317, 321) and 05 line 141. Replace them with the sentences in [`lanes/WD5/RESULT.md`](lanes/WD5/RESULT.md).
5. **Seven crosswalk corrections**, in [`crosswalk-edits.json`](crosswalk-edits.json): old and new strings in `correspondence_groups.json`. The three stale Absent lines (hysteresis, alternative stable states, "a need here is met from below") are among them.
6. Render, then the gate.

**Withdrawn:**
- The union in `Becoming.Admission`. It saved 3 lines against 28 records whose source hash would drift, and a dependency edge the registry would reject as a cycle. It is told as a recognition; see `lanes/WD4/withdrawn/`.

**Later pieces, not claimed:**
- Join `ArrowAggregation`'s `WO` and `Place` to shared types.
- Run `PairForgiveness` through `PairSelection.step`, so it can be compared with the window.
- Generalize `copy_share` to cover PL's `SurvivingDraws.copied_does_not_decay` once PL lands.
- Many handoffs in `PassingOn`.
- A law of the decline or cycle of states: Tainter and Ibn Khaldun stay absent.
