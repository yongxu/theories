# P1: free mass on a real learner — results

AI-written (row PL, Claude), 29 November 2026. Implements [PREREG.md](PREREG.md) with its Amendment 1. Nothing in PREREG.md was changed.

**Run 1 is the pre-registered run. Its verdicts: predictions 1, 2, 3, 5 PASS; prediction 4 FAIL (at m = 8).** After run 1 was seen, a coupling between the data stream and the MLP's initialisation was found in my implementation (below). Run 2 removes it and is reported separately as **post hoc and exploratory**: it does not replace run 1's verdict.

Files (all in this folder): `run_p1.py` (deterministic, pure stdlib); `raw.csv` (run 1, 4,000 rows; per-m chunks `raw_m{4,8,16,32}.csv`); `raw_run2.csv` (run 2; chunks `raw_run2_m*.csv`); `analysis.md`, `analysis_run2.md` (the script's printed analysis); `exact.txt`; `run.log`, `run2.log`. Reproduce: `python3 run_p1.py exact`, `python3 run_p1.py run 4 8 16 32`, `python3 run_p1.py analyse` (run 2: `run2`, `analyse2`). Re-running `analyse` on the run-1 chunks reproduced `raw.csv` byte for byte (md5 `5c7df014d2f02cac4e98529510ce73b1`). Each full run took about 3 minutes, single-process.

## Exact free mass

W = 127; lump weights (k = 0..15) = 7, 8, 9, 7, 8, 9, 7, 8, 9, 7, 8, 9, 7, 8, 9, 7.

| m | Σ_k p_k(1−p_k)^m |
|---|---|
| 4 | 25454976760/33038369407 = 0.770467102853 |
| 8 | 5105963903267147560/8594754748609397887 = 0.594079069457 |
| 16 | 205918150452195226455872303990277160/581652040856250348581103942808504447 = 0.354022914024 |
| 32 | 338005853035198123258491684050353951200513923441075929197711938488360/2663929894742056100306969189121904667234910335072320623670390463139967 = 0.126882412973 |

## Run 1 (pre-registered)

All intervals are mean ± 2.576·sd/√n (Amendment 1), sd the sample sd.

### Prediction 1 (implementation): exact value within the 99% interval of mean M_m — **PASS**

| m | exact | mean M_m | sd | 99% interval | contains exact |
|---|---|---|---|---|---|
| 4 | 0.770467 | 0.772677 | 0.037753 | [0.765800, 0.779554] | yes |
| 8 | 0.594079 | 0.601181 | 0.066010 | [0.589157, 0.613205] | yes |
| 16 | 0.354023 | 0.354055 | 0.081892 | [0.339139, 0.368972] | yes |
| 32 | 0.126882 | 0.132638 | 0.064222 | [0.120940, 0.144336] | yes |

### Prediction 2 (Good–Turing): paired N₁(m+1)/(m+1) − M_m, interval contains 0 — **PASS**

| m | n | mean | sd | 99% interval |
|---|---|---|---|---|
| 4 | 200 | −0.021677 | 0.272408 | [−0.071296, +0.027942] |
| 8 | 200 | −0.026737 | 0.267460 | [−0.075455, +0.021981] |
| 16 | 200 | −0.004937 | 0.184128 | [−0.038477, +0.028602] |
| 32 | 200 | −0.005517 | 0.096925 | [−0.023172, +0.012138] |

### Prediction 3 (arm A, learner T): E_u − M_m/2, interval contains 0 — **PASS**

| m | n | mean | sd | 99% interval |
|---|---|---|---|---|
| 4 | 200 | +0.010748 | 0.107134 | [−0.008767, +0.030263] |
| 8 | 200 | +0.012402 | 0.092971 | [−0.004533, +0.029336] |
| 16 | 200 | +0.002894 | 0.078182 | [−0.011347, +0.017135] |
| 32 | 200 | +0.001122 | 0.047573 | [−0.007543, +0.009788] |

### Prediction 4 (arm A, learner N, seeds where N interpolates and factorises): E_u − M_m/2, interval contains 0 — **FAIL**

| m | share interpolates | share factorises | share both (n) | mean | sd | 99% interval | contains 0 |
|---|---|---|---|---|---|---|---|
| 4 | 1.000 | 0.275 | 0.275 (55) | −0.004152 | 0.107767 | [−0.041584, +0.033281] | yes |
| 8 | 1.000 | 0.140 | 0.140 (28) | −0.042885 | 0.075238 | [−0.079513, −0.006258] | **no** |
| 16 | 1.000 | 0.130 | 0.130 (26) | −0.033465 | 0.076966 | [−0.072348, +0.005418] | yes |
| 32 | 1.000 | 0.155 | 0.155 (31) | −0.014478 | 0.040844 | [−0.033375, +0.004419] | yes |

At m = 8 a t-interval (t₂₇ = 2.771) would be [−0.0823, −0.0035]: it also excludes 0, so the normal stand-in does not decide the verdict.

For comparison only (not a prediction), arm A, learner N:

| m | all 200 seeds: mean, 99% interval | interpolates, not factorises: n, mean, 99% interval |
|---|---|---|
| 4 | −0.001929 [−0.018353, +0.014494] | 145, −0.001086 [−0.018826, +0.016654] |
| 8 | −0.011732 [−0.026020, +0.002555] | 172, −0.006661 [−0.021978, +0.008656] |
| 16 | −0.005335 [−0.016612, +0.005943] | 174, −0.001131 [−0.012546, +0.010284] |
| 32 | −0.003839 [−0.010596, +0.002919] | 169, −0.001887 [−0.009053, +0.005279] |

### Prediction 5 (control, learner C): E_u = 0 exactly — **PASS**

E_u = 0 exactly (as a fraction) on 200 of 200 seeds at each m = 4, 8, 16, 32.

### Readings per "What refutes what" (run 1)

- 1 and 5 pass: no sign of a code error in the free-mass or control computations.
- 2 and 3 pass: the independence reading and the implementation stand for learner T.
- **4 fails at m = 8 on interpolating, factorising seeds.** By the pre-registered reading, this is a refutation to keep in TESTS.md: the half law failed for learner N on seeds where it met the stated premises (it interpolates and factorises), which contradicts the reading that those premises are all the theorem needs. The sign is negative: N got unread lumps right more often than half the time.
- Learner N factorises through π on a minority of seeds: 27.5%, 14.0%, 13.0%, 15.5% at m = 4, 8, 16, 32. It interpolates on every seed. Most of the time, then, the MLP does not read through π. Per the prereg this is a finding about the learner, not a failure of the theorem.

### What was found after run 1 (diagnosis, not a reinterpretation)

In my implementation the data stream (arm-A lump labels, control bit, draws) is `random.Random(seed)`, my stand-in for `default_rng(seed)`. Amendment 1 sets the MLP's initialisation to `random.Random(seed)` as well. The two are the same Mersenne Twister stream. Each label is the top bit of one 32-bit output. Each MLP weight `uniform(-0.5, 0.5)` consumes two outputs, and its sign is the top bit of the first of them. So **MLP parameter k ≥ 0 exactly when the label of lump 2k is 1**. This was checked on every seed: 1600/1600 for k = 0..7, i.e. the first eight input weights carry the labels of lumps 0, 2, …, 14, read or unread. In run 1, learner N's initial state therefore depends on the labels of unread lumps. In the original design (numpy PCG64 against sklearn's MT19937) the two streams were effectively independent.

This names a premise that the prereg's list (interpolates, factorises) leaves out: the learner's choice on unread lumps must be independent of the unread labels given the record. That is the content of the refutation reading above. It is not a way out of the failure. Whether the coupling *caused* the m = 8 excursion is not established. A 4-of-4 test at 99% could also give one excursion by chance. What I can say is this. In run 1, all twelve of N's means (four restricted, eight in the comparison table) are negative. In run 2, ten of the twelve are positive. The subsets overlap, so these are not independent signs. That points the same way, and it is only suggestive.

## Run 2 (post hoc, exploratory: designed after run 1 was seen)

The only change is the data stream: `random.Random(seed + 2·10⁶)`. The MLP stays on `random.Random(seed)` and T's coins on `random.Random(seed + 10⁶)`. Everything else is identical.

| prediction | run 2 result | verdict by its criterion |
|---|---|---|
| 1 | means 0.770551, 0.592441, 0.350354, 0.134843; intervals [0.764776, 0.776326], [0.581489, 0.603393], [0.335033, 0.365675], [0.122299, 0.147386]; all contain the exact value | PASS |
| 2 | means −0.009551, +0.012559, +0.008469, −0.010449; intervals [−0.059615, +0.040513], [−0.034515, +0.059633], [−0.027725, +0.044664], [−0.029077, +0.008179] | PASS |
| 3 | means −0.003307, +0.001732, +0.001988, −0.000689; intervals [−0.022043, +0.015428], [−0.015087, +0.018551], [−0.010325, +0.014302], [−0.009173, +0.007795] | PASS |
| 4 | n = 46, 23, 19, 31; means +0.007360, +0.032865, −0.012640, +0.001016; intervals [−0.031928, +0.046649], [−0.003893, +0.069624], [−0.067975, +0.042695], [−0.020012, +0.022044] | PASS |
| 5 | E_u = 0 exactly on 200/200 seeds at every m | PASS |

In run 2, N interpolates on 100% of seeds at every m. It factorises on 23.0%, 11.5%, 9.5%, 15.5% at m = 4, 8, 16, 32. Run 2's prediction-4 subsets are small (19 to 46 seeds), and the m = 8 interval only just contains 0. This is weak evidence that the half law holds for N once its randomness is independent of the labels. It does not overturn run 1.

## Implementation choices (where PREREG.md left a choice open; the most literal reading taken)

1. **Data generator.** Amendment 1 replaces numpy but names no stdlib stand-in for `default_rng(seed)`. I used `random.Random(seed)`, one fresh instance per (seed, m) cell, consumed in this order: 16 arm-A lump bits (`getrandbits(1)`, lumps 0..15), 1 control bit, then m+1 draws. Both arms share the draws, so M_m and N₁ are the same for both. This choice caused the coupling described above (run 1); run 2 changes it.
2. **Draws from w/W.** Each draw is exact: `randrange(127)` mapped through the cumulative weights.
3. **Encoding.** Bit i = (x >> i) & 1 (least significant first), mapped to ±1.
4. **MLP parameters.** "Weights drawn uniform in ±0.5" was read as all parameters, biases included. Draw order: W1 (8×6, row-major), b1 (8), output weights (8), output bias. Gradients are exact, for mean cross-entropy through the sigmoid output and tanh hidden layer. The update is simultaneous each epoch (full batch over the m drawn records, repeats counted).
5. **The constant-label rule.** "If every drawn label is equal it predicts that label" was kept for N: Amendment 1 says every other setting is unchanged. N trains only on the first m draws.
6. **T's coins.** `random.Random(seed + 10⁶)` draws 16 bits in lump order, one per lump (so T factorises), and they are used only on unseen lumps.
7. **N₁(m+1)** counts the lump ids that occur exactly once among all m+1 draws.
8. **"Weight share"** divides by W = 127 for both M_m and E_u. Both are computed as exact fractions, and the CSV stores them as `a/127`.
9. **Interpolation and factorisation.** Interpolation means zero errors on the m drawn inputs. Factorisation is checked over all 64 inputs (16 lumps).
10. **Statistics.** Prediction 1 ("over all seeds") is evaluated per m, since the exact value depends on m. sd is the sample sd (n−1). In prediction 4 the interval uses n = the restricted count with z = 2.576, per Amendment 1's normal stand-in; the t check at m = 8 is given above.
11. **Extra rows.** Learners T and N were also run on the control arm. Those rows are in the CSV and no prediction uses them.
12. **Where results go.** PREREG names `experiments/free-mass-recognition/` and a TESTS.md row on landing. By the instruction for this task, everything was written only in `tmp/pl-1129/p1/`. Nothing was landed and TESTS.md was not touched.

Landed 29 November 2026 by row PL into `experiments/free-mass-recognition/`, with `TESTS.md` row PL-P1.
