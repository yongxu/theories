# RESULTS — `Q14-PROSPECTIVE-QOLD-OPEN-SUBSTRATE-V1`

- **Verdict (frozen rule)**: **`SUPPLY_LIMITED`**. No Gray-Scott world produced mixed fates at the pre-registered level, so `H1` (supply of `Ker(QOld)` splits) failed before `H2`/`H3` could be tested.
- **Standing**: `author-built`. Locally integrated lattice ODEs, not external-world data. `T1-09` `G3` fails by construction. **`q14_positive_half_closed = false`**, and `L11` is unchanged.
- **Freeze**: commit `07796b8ea2` (`FREEZE-SPEC.json` `spec_sha256 = 02bfb631…6681`). The held-out run happened after that commit, with `git_at_run.head = 07796b8ea2…` and `locked_files_clean_in_git = true`. Single shot, nothing retuned.
- **Runtime**: `56.6 s` wall and `41.6 s` CPU under load average `11–25`. This **exceeds the `< 45 s` target**. It was not optimised afterwards, because changing `prospective_eval.py` would break the lock.

## 1. What the substrate did (pre-registered counts)

| World | `(F, k)` | train viable | held-out viable | mixed by training (`minority ≥ 3/24`)? |
|---|---|---:|---:|---|
| `W1` | `(0.0367, 0.0649)` | `0/24` | `0/24` | no, all collapse |
| `W2` | `(0.026, 0.051)` | `23/24` | `22/24` | no, minority `1/24` |
| `W3` | `(0.022, 0.061)` | `0/24` | `0/24` | no, all collapse |
| `W4` | `(0.014, 0.047)` | `0/24` | `0/24` | no, all collapse |
| Allee control | — | `21/24` | `20/24` | **yes** |

There were zero mixed Gray-Scott worlds, so `gs_primary`, `gs_H3` and the pooled McNemar are undefined. Rule step 1 gives **`SUPPLY_LIMITED`**.

## 2. Negative control (Allee/Nagumo), pre-registered tests

| `t` | `MAJ` | `QOLD_BIN` | `QOLD4` | `SPEC4` | `SPEC_FULL` | `RAND4` | `RANDSPEC4` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `0` | `5/6` | `5/6` | `7/8` | `5/6` | `5/6` | `19/24` | `5/6` |
| `300` | `5/6` | `1/1` | `1/1` | `5/6` | `5/6` | `5/6` | `5/6` |
| `750` | `5/6` | `1/1` | `1/1` | `5/6` | `5/6` | `1/1` | `5/6` |
| `1500` | `5/6` | `1/1` | `1/1` | `5/6` | `5/6` | `1/1` | `5/6` |
| `3000` | `5/6` | `1/1` | `1/1` | `5/6` | `5/6` | `1/1` | `5/6` |

- At `t = 300` and `t = 1500`: `QOLD_BIN` split pairs `0` (out of `46` and `196` collisions). `H1` fails and `H2` fails (McNemar `SPEC4` vs `QOLD4`: `b = 0`, `c = 4`, `p = 1`). **No control false alarm**, and no full pass.
- Control `H3` "passes" (`SPEC4 − MAJ = 0` at `t = 0`).

## 3. What this does and does not tell us

1. **Supply, even with full author control.** All four untuned literature points from memory gave either near-certain extinction of the initial pulse (`W1`, `W3`, `W4`: mean `v` at `t_obs` is below `1e−30` in every held-out run) or near-certain persistence (`W2`). Mixed fates, which a `Ker(QOld)` split needs, were rare: `3/48` runs in `W2`. In this setup, an emergent substrate did not supply splits at the frozen scale. We do not retune `(F, k)` to manufacture them (PROTOCOL §8 stop line).
2. **The control did not exercise Reading B.** We meant the Allee control to carry a pre-existing distinction that `QOld` cannot see. In fact its fate followed the spatial mean, which `QOld` contains: `QOLD4` was perfect from `t = 300`. So the run shows only that the pipeline does not raise a false alarm when `QOld` is sufficient. It does **not** show that `G4` as worded tells emergence apart from coarse-readout artefacts. That question remains open.
3. **Two design flaws, found after the run (erratum-level; the frozen result is unchanged):**
   - `SPEC4` drops the spatial means, so it is **not a refinement of `QOld`**. A fair "raw observer" should contain the old readout, for example `QOld ⊕ spectrum`. In the control, `SPEC4` sat at the majority rate while `QOLD4` was perfect.
   - `H3` was measured with `SPEC4` only. In the control, the fate was already partly readable at `t = 0` from `QOld`: `QOLD4 = 7/8` against `MAJ = 5/6`. Yet `H3` reported "no pre-existing distinction", because `SPEC4` could not see the mean. **A check on when a distinction first exists inherits the blind spots of the observer that runs it.** This is the empirical counterpart of `T1-11` (`selfAuditCannotDetectOwnBlindness`). Any future protocol must run `H3` with the union of every observer, `QOld` included.
4. **Post-hoc and descriptive only, no evidential weight.** In `W2`, one held-out collapse (seed `501000`) was already extinct at `t_obs`, so `QOld` could see it. The other (`501009`) was alive at `t_obs`, with mean `v = 0.2205`, inside the range of the viable runs, and went extinct later. That is a single anecdotal `Ker(QOld)` split candidate, far below the pre-registered `≥ 5` split pairs, and it was found only by looking after the run.

## 4. Checks run

- `python3 -B -m unittest discover -s empirical/synthetic/q14-prospective-qold-open-substrate-v1 -p "test_*.py"`: all tests pass (determinism; no time-indexed comparison or parameter reassignment in `substrate.py`; held-out-label blindness; quotient fitted on training baseline only; disjoint seeds; no `history/` import; exact `Fraction` scoring; Parseval; verdict rule; freeze locks; results bound to the freeze).
- `python3 -B prospective_eval.py --verify-freeze` prints `FREEZE OK`.
- Not run: any full repository suite, Lean build or `cutover_verify` (no `.lean` or shared files touched).

## 5. Next step and stop

This substrate line stops here. We will not retune it or start a v2 of this pilot without a new reason. The actionable output is the `external-world` protocol in [`docs/design/Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md`](../../../docs/design/Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md), which carries over the two fixes above: the raw observer must refine `QOld`, and `H3` must use the union observer. A genuine Gate-1 run needs Ren's authorisation for the data steps listed there.
