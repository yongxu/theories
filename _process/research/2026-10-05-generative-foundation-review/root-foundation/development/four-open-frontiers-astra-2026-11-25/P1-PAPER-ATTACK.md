# P1 Paper Attack: Exact Minimum Headroom DP from First Contradiction to Executed Remedy

*AI-written pre-Lean design and falsification spec (25–26 November 2026), implementing Astra Ultra's `P1` specification beyond Track 4 (`Becoming.EndogenousDetectionRace` Part C).*

## 1. Exact Target & Separation from Track 4

Track 4 (`Becoming.EndogenousDetectionRace` Part C, landed on `main` `fd2868daf`) proves:
- `watch_quiet_iff_fits` & `watch_earliest`: world-free characterization of quiet prefixes on intact contact keys.
- `remedy_not_identified`: two individually rescuable worlds with incompatible remedies.
- `capture_locks_registration`: alarm fires while gate suppresses the intended action.

What **`Becoming.EndogenousHeadroomDP`** proves **strictly beyond** Track 4 and `ActiveInquiryLoop.exploration_margin_sandwich_viable`:
1. **Exact Minimax Headroom Iff Theorem (`minHeadroom_le_iff_exists_strategy`):**
   Given a finite transition table $q \xrightarrow{a,o,c} q'$ (issued action $a$, public receipt $o$, nonnegative debit $c \in \mathbb{N}$), worst prior debit $d_h(q) \in \mathrm{Option}\ \mathbb{N}$ across paths compatible with contradiction prefix $h$, and worst post-diagnosis remedy debit $b_r(q) \in \mathbb{N} \cup \{\infty\}$, define:
   - $d_{a,o}(q') = \max_{q \xrightarrow{a,o,c} q',\ d(q)=\text{some } d_0} (d_0 + c)$
   - $V_0(d) = \min_{r} \max_{q:\ d(q)=\text{some } d_0} (d_0 + b_r(q))$
   - $V_{k+1}(d) = \min\bigl(V_0(d),\ \min_a \max_o V_k(d_{a,o})\bigr)$
   Then **$V_k(d_h) \le H$ iff there exists a receipt-only $k$-probe strategy whose worst total debit across all compatible physical continuations is $\le H$** (constructive synthesis forward; universal lower bound backward).
2. **`2 vs 4` Correlated Headroom Separation (`correlated_headroom_2_vs_naive_sum_4`):**
   When past and future debits anti-correlate through hidden world state (`d(w_L) = 2, diag = 0` vs `d(w_R) = 0, diag = 2`), `V_0 = ∞`, `V_1 = 2`, every 1-probe strategy fails at `H = 1`, while the naive additive bound `max_prefix + max_diag = 4` falsely rejects `H = 2, 3`.
3. **Obstruction Countermodels:**
   - `silent_positive_debit_cycle_no_finite_headroom`: a quiet loop accruing debit $\ge 1$ per step defeats every finite global headroom bound $H$.
   - `captured_action_breaks_winning_strategy`: silent gate substitution on the post-diagnostic remedy flips a winning `H = 2` strategy's cost to $\infty$.

## 2. Anti-Cheat Gates (`F1–F4`)

- **F1 (Receipt-only invariance):** Controller depends strictly on public receipts `(a, o)` under hidden state renaming, with zero plant IDs or floor constants leaked into its transition tables.
- **F2 (Non-trivial mechanism):** Require two incompatible remedies and positive useful work on intact runs (`0` intact false alarms on multi-phase healthy variation, ruling out unconditional braking and stationary first-return false alarms).
- **F3 (Beyond naive search / sum):** Demonstrate both the `2 vs 4` correlated separation and the strict `H = 1` lower bound.
- **F4 (Full trajectory accounting):** Charge probes, prefix debits, and capture substitutions honestly.
