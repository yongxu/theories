# Erratum (`t1-15-constrained-authority-v1` · 2026-12-23)

**Read this before `RESULTS.md`.** The arithmetic stands. Two of the five `PASS` verdicts do not, so the overall verdict is **`MIXED`**, not `PASS`.

## What was changed, and what was not

- `PROTOCOL.md`, `run_authority_study.py`, `test_authority_study.py`, `FREEZE-SPEC.json` and `results/summary.json` are unchanged by this erratum. The protocol text therefore still shows the wording criticised below.
- `RESULTS.md` gained one line that points here. Its table still prints the verdicts the program computed. `status.json` carries the corrected verdicts, keeps the computed ones under `verdicts_as_computed`, and has the new hash of `RESULTS.md`.
- Running `run_authority_study.py` again would overwrite `RESULTS.md` and `status.json`, and so erase the pointer and the corrected verdicts. Restore them from git afterwards.

## 1. The protocol was rewritten after results existed

The first commit (`49104a88a5`, 13:30) contained the protocol, the code, the hash lock and the results together. Nothing in git shows the predictions existing before the results. Commit `f7fd7e3914` (14:27) then changed H3 and H5 inside the section headed "Pre-Registered Hypotheses and Rival Baselines", re-hashed the lock and kept every `PASS`. Neither fact was stated in this folder.

So "pre-registered" should be read as "specified", and `FREEZE-SPEC.json` as a hash lock on the current files, not as evidence that the predictions came first. The first wording was:

- **H3, coordination residual:** "both observe `sig_fine(w) = w`, but authority can enact a joint action unavailable to uncoordinated fixed rules under the same budget. Predicted gap: strictly positive."
- **H5, delayed sunset:** "(`slip in {0, 1, 2, 4, 8, 12}` extra rounds before stepping down): locate the exact slip threshold where temporary authority loses to `maintain`."

## 2. H5: not met as first written

On the first sweep, the longest delay (`12`) gives a tie, `160 = 160`. Temporary authority loses nowhere in it. Delays `13` and `16`, and the split into "tie" and "strict loss", were added afterwards. The first strict loss, at delay `13` (`167 > 160`), is correct arithmetic and a later addition.

**Corrected verdict:** `NOT_MET_AS_FIRST_WRITTEN`.

## 3. H3: an identity check, not a test

- The "information-equalized null" calls the same deterministic function twice with the same arguments. Its gap is `0` whatever the model says.
- The privileged gap is positive because the coarse signal merges worlds that both have positive weight.
- The first residual, `84`, compared two scenario costs with different stipulated capacities. It was removed from `RESULTS.md` without a note, and is withdrawn here.
- The replacement gives the "uncoordinated" side actions `(0, 1)` out of four. Loss is zero only when the action equals the world, and worlds `2` and `3` have positive weight in all three priors. The gaps `13/2`, `46/5` and `34/5` are therefore positive by construction. There is one decision maker and no joint action, so this says nothing about coordination.

**Corrected verdict:** `NO_VERDICT_IDENTITY_CHECK`. A real test needs at least two agents with the same information, a payoff that depends on their joint action, a decentralised outcome that comes from their own choices, and conditions under which the gap could be zero.

## 4. Limits on what still stands

- **H1.** The thresholds `49 / 11 / 4` are real finite computations and hold **when newcomers are offered entry in every round**. If intake may pause, a start from stock `1` can also reach quota `5`.
- **H1, exclusion cost.** `24` untaught newcomers over the first 108 rounds is the build-up cost only. At quota `5` the model admits no untaught newcomer, against `4` per round at quota `1`. The shortfall is `40` at round 116 and grows by `4` per round for good. Total entry stays `5` per round in both states.
- **H2.** `shared_info` and `budget` are labels in the output. Neither enters the cost, so the three modes were compared over the same scenario and horizon with stipulated capacities, not under equal information or an equal budget.
- **H4.** The break-even values follow from the stated cost formula.
