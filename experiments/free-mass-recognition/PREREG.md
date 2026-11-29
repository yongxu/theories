# P1: free mass on a real learner — pre-registration

AI-written (row PL, Claude), frozen 29 November 2026 before any code for it is written or run. Changing anything below after a run makes the run exploratory, not a test.

## What it tests (Rule 2: applying a theorem is a recognition)

The core theorems of `Becoming.SurvivingDraws` / `Becoming.FreeMass` hold of whatever meets their premises. P1 asks whether two actual learners meet them: whether each reads through a stated lumping π (its predictions factor through π) and interpolates its record. The identities themselves are checked as implementation checks.

## Setup (fixed)

- Domain: 64 raw inputs `x ∈ {0..63}`, encoded as 6-bit vectors; lumping `π(x) = x // 4` (16 lumps of 4 inputs).
- Weights: `w(x) = 1 + (x mod 3)` (natural numbers; whole `W = Σ w`).
- Sample sizes `m ∈ {4, 8, 16, 32}`; 200 seeds per cell; numpy `default_rng(seed)` with seeds `1000..1199`.
- Draws: `m` independent draws from `w/W` (and one more draw, the `(m+1)`-th, for Good–Turing).
- **Arm A:** each lump's label an independent fair bit; every input carries its lump's label.
- **Control arm:** one fair bit shared by all lumps.
- Learners: (T) tabular over lump ids, predicting the record's label for seen lumps and a fair coin (independent seed stream `seed + 10^6`) for unseen lumps; (N) an MLP on the 6 raw bits (sklearn `MLPClassifier(hidden_layer_sizes=(32,), max_iter=2000, random_state=seed)`; if every drawn label is equal it predicts that label); (C, control arm only) copies the first observed label everywhere.

## Quantities (exact, per seed)

- `M_m`: free mass = weight share of inputs whose lump is absent from the first `m` draws.
- `E_u`: error mass on unread lumps = weight share of inputs in unread lumps predicted wrong.
- `N₁(m+1)`: number of lump labels occurring exactly once among all `m+1` draws.
- Interpolation: zero errors on the drawn inputs. Factorisation through π: no two inputs of one lump predicted differently.

## Predictions

1. (implementation) Over all seeds, the mean of `M_m` lies within the 99% interval of `Σ_k p_k (1−p_k)^m` (exact value printed; interval: mean ± 2.576·sd/√200).
2. (Good–Turing) The paired mean of `N₁(m+1)/(m+1) − M_m` has a 99% t-interval containing 0, every m.
3. (arm A, learner T) The mean of `E_u − M_m/2` has a 99% t-interval containing 0, every m.
4. (arm A, learner N) Same as 3, **restricted to seeds where N interpolates and factorises**; and the share of seeds where N factorises is reported.
5. (control, learner C) `E_u = 0` exactly on every seed with `m ≥ 1`.

## What refutes what

- 1 or 5 failing: the code is wrong (no claim about the theorems).
- 2 or 3 failing: the independence reading or the implementation is wrong; investigate before any telling.
- 4 failing on factorising, interpolating seeds: the half law fails for that learner although it meets the stated premises, which would contradict the reading that those premises are all the theorem needs — a refutation to keep in TESTS.md.
- N failing to factorise on most seeds is not a failure of the theorem: it is the finding that the MLP does not read through π (its error then need not be half), reported as such.

## Where results go

`experiments/free-mass-recognition/` (script, raw CSV, RESULTS.md), TESTS.md row on landing.

## Amendment 1 (29 November 2026, before any code was written or run)

numpy and scikit-learn are not installed on this Mac, and nothing is downloaded for this test. The script is pure-stdlib Python, so:

- Learner N becomes a pure-Python MLP: 6 raw bits (as ±1), 8 tanh hidden units, sigmoid output. It uses `random.Random(seed)` with weights drawn uniform in ±0.5, full-batch gradient descent on mean cross-entropy over the drawn record (repeated draws counted), learning rate 0.5 and 1,000 epochs, and predicts `true` where the output is ≥ 0.5.
- Intervals: the mean ± 2.576·sd/√n normal interval stands in for the t-interval (n = 200; the difference is immaterial at this n).
- The predictions, refutation readings and every other setting are unchanged.
