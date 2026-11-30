# READ-1: independent read of RateEnds.lean (row OE2, lane oe2-rate)

Read only: RateEnds.lean (804 lines), AxiomsRateEnds.lean/.log, GeometricRate.lean (heads and the cited statements), LocksAndSpread/KrausConserved/PeripheralSpectrum for cited names. Nothing was run.

## Findings, by severity

### 1. (medium) Head lines 37-39: "exactly (rho*, inf) ... [rho*, inf) otherwise" is not a theorem, and the head does not say so
- Sentence: "So, for rho* > 0 the largest modulus inside the circle (rho*^2 for channels), the set of rates s > 0 is exactly (rho*, inf) when a Jordan block sits at modulus rho* on the decaying part, and [rho*, inf) otherwise."
- Lean: only the iffs `chain_rate_of_eigen_le_iff`, `channel_rate_of_eigen_le_iff`, `exists_bound_iff_of_eigen_le(_of_invariant)`. Each carries the side premise `heig` (all eigenvalues inside the circle have modulus <= s). The set statement needs the lower bound (`chain_rate_ge_of_eigen`, `rate_ge_of_eigen` in GeometricRate), the strict case (`..._of_eigen_lt`), and that `hsemi` holds vacuously at every modulus s > rho* (a decaying generalized eigenvector at modulus s >= 1 is also excluded, via `norm_lt_one_of_mem_decayingOf_of_eigen`). That last step is not proved in this file. The implementer's own summary calls it "a reading of these theorems"; the head, which a reader sees first, states it as "exactly" with no such flag.
- Fix (wording): "Read together with GeometricRate's lower bound and strict sufficiency (an argument, not a theorem of this file), the set of rates ..."
- Fix (theorem, within reach, and stronger than the head): drop `heig`, because a rate forces it (`chain_rate_ge_of_eigen`, `rate_ge_of_eigen`, and for maps a one-line eigenvector computation). State:
  - `chain_rate_iff (P) (hs : 0 < s) : (exists C >= 0, forall g decaying, forall n i, |avgPow P n g i| <= C * s^n * ||g||) <-> ((forall mu, (avgLinC P).HasEigenvalue mu -> ||mu|| < 1 -> ||mu|| <= s) /\ (forall mu, ||mu|| = s -> forall v in decayingOf (avgLinC P), v in maxGenEigenspace mu -> avgLinC P v = mu • v))`
  - `channel_rate_iff` with `||mu||^2` in place of `||mu||` in both clauses, and `adjointLin Φ`, `decaying Φ`, `Φ.adjoint A = mu • A`.
  Forward direction: `chain_rate_ge_of_eigen` plus `chain_eigen_of_rate`. Backward direction: `chain_rate_of_eigen_le`. This turns the head's "reading" into a theorem and removes a premise that is only an artefact of how the sufficiency theorem was stated. Optional corollary: s is a rate and s' > s implies s' is a rate.

### 2. (low-medium) Head and brief item 4: the boundary stops at rho > 0; the rho = 0 case (shift3) is neither handled nor listed as not reached
- GeometricRate says `shift3_boundary_wall` is "the same failure at rho* = 0, outside 0 < rho". RateEnds never mentions shift3 or rho = 0, and its "What is not reached" omits it.
- Lean: `jordan_pair_eq_zero` needs `hρ : 0 < ρ` only for `pow_pos` and the division. At rho = 0 (mu = 0) the hypothesis `‖T^k u‖ <= M * 0^k` gives `T u = 0` at k = 1, hence `w = 0` with no growth argument. So `eigen_of_pointwise_bound` holds for `0 <= rho`. The equivalence at rho = 0 would read: `rate at 0 iff maxGen 0 <= eigenspace 0 iff T = 0 on the decaying part`.
- Fix (wording): add to "What is not reached": "(v) rho = 0 (and s = 0 for chains and channels) is outside the equivalences; `shift3_boundary_wall` is not covered."
- Fix (theorem): `jordan_pair_eq_zero'` with `hρ : 0 <= ρ`, the case `ρ = 0` handled by `have := hM 1; simp at this; ...`.

### 3. (low) Head line 89: "Premises are stated in each docstring" is false
- Declarations with no docstring: `halfJ_stochastic`, `avgLinC_halfJ`, `halfJ_adjoint_D`, `halfJ_adjoint_W`, `halfJW_ne_zero`, `halfJD_mem_maxGen`, `halfJD_mem_decaying`, `minPos_pos`, `minPos_le`, `minPos_le_one`. (`halfJD` and `halfJW` have one-line docstrings.) `minPos_le_one` has the `Stochastic P` premise, which no docstring states.
- Fix: say "Premises are stated in the docstring of each named theorem of the head; unnamed helpers carry none", or add one-line docstrings, with `minPos_le_one` naming `Stochastic P`.

### 4. (low) `hp1 : p <= 1` is redundant in `mass_off_path_rate`, `mass_off_path_geometric` and `gaps_sum_path_rate`
- Lean: with `Stochastic P` and `hp`, every nonempty row has a positive entry that is <= 1, so `p <= 1` follows whenever `ι` is nonempty. When `ι` is empty the statements are vacuous (`i : ι`). The bound `1 - p^N >= 0` also follows from `mass_off_card_le_path` itself, since `avgPow ... >= 0`.
- The head states "0 <= p <= 1 below every positive entry" as a premise.
- Fix (theorem): drop `hp1` and derive `0 <= 1 - p^N` as `(avgPow_nonneg ..).trans (mass_off_card_le_path ..)`. Removing it also lets `mass_off_minPos_rate` skip `minPos_le_one`.

### 5. (low) Sharper `delta` within reach; head (iii) "Whether `1 - p^N` is sharp is not studied" understates what is available
- A non-absorbing state reaches an absorbing one by a path of at most `N - 1` steps (a shortest path has distinct states), and absorbing states stay put. So the chance of being off the absorbing states after `N` steps is at most `1 - p^(N-1)` for `N >= 1`.
- The proof by induction in `mass_off_le_one_sub_pow` gives this for `k = N - 1` by the same argument once reach-in-`N-1` is proved. (`mass_off_card_lt_one` is stated at `N`, so the sharper form needs the "grows by step `N - 1`" count.) This is not proved.
- Suggested statement: `avgPow P (card ι - 1) (offAbsorbing P) i < 1`, hence `mass_off_path_rate'` with `(1 - p^(N-1)) ^ (n / (N-1))` when `N >= 2`.
- Fix (wording): head (iii) may say "a sharper `p^(N-1)` with exponent `n / (N-1)` is plausible, not proved".

### 6. (low) The wall's iterate energy is argued, not computed, and could be computed
- Head (lines 49-51) is honest ("argued, not computed here"). The computation is short: `adjoint^[k] diag(0,1,0) = diag(k/2^k, 1/2^k, 0)` by induction through `avgLinC_halfJ`, and `energy` is the sum of `‖Z i j‖^2` (`energy_eq_sum`), giving `(k^2 + 1)/4^k`, so `energy / (1/4)^k = k^2 + 1`.
- Fix (theorem): `halfJ_iterate_energy (k) : energy (halfJChannel.adjoint^[k] halfJD) = ((k:ℝ)^2 + 1) / 4^k`. This makes the numerical claim of the head proved rather than argued. The wall itself does not need it.

### 7. (low) `exists_channel_certificate` carries little beyond `channel_rate`
- Statement: `exists m >= 1, exists M >= 0, (energy (Φ*^s A) <= M * energy A for s < m) and (energy (Φ*^m A) <= 1/2 * energy A)`. This is an existence statement derived from `channel_rate`, and the head says so ("complete ... does not say how to find m"). Honest. It is not an explicit constant in any sense.
- Fix (wording only): in the implementer summary and any front line, classify target 3(c) as "certificate form only; no explicit constant", which the head already does. No Lean change needed.

## What is honest and checks out

- `channel_rate_of_step` is correctly described (c^-1 M (c^(1/m))^k, premises m >= 1, 0 < c <= 1, 0 <= M, step bound on `s < m`), and GeometricRate states the norm version only (`norm_pow_apply_le_of_step`), so the energy version is new.
- "Not reached (i)" (no constant from the Kraus operators) is precise: the reasons (spectral gap on the decaying part, conditioning of a Jordan basis) are the right ones, and the tree has no such bound. A grep for "spectral gap", "Jordan basis", "condition number" in the tree found nothing.
- "Not reached (ii)" is precise: `mass_off` does not control the remainder inside closed classes, and the files use `gaps_sum_geometric` with existential constants.

## Checks that came out right

1. Necessity theorems: `smul_pow_apply_of_jordan` and `jordan_pair_eq_zero` need no finite dimension and match the head (including `0 < rho`, `‖mu‖ = rho`); the inequality in the docstring, `k rho^k ‖w‖ <= rho M rho^k + rho rho^k ‖u‖`, matches the proof.
2. `eigen_of_pointwise_bound` and `eigen_of_rate`: premises stated correctly (T keeps W, 0 < rho, the bound on W only, `‖mu‖ = rho`), and no finite dimension is used.
3. The two map equivalences match their statements (premises `heig` and `FiniteDimensional` stated; `C >= 0` included) and are assembled from GeometricRate's sufficiency with the right shapes.
4. `chain_eigen_of_rate`, `chain_rate_of_eigen_le_iff`: the chain claims match; "no premise on P" is true for `chain_eigen_of_rate` and for the iff (`chain_rate_of_eigen_le` also has none).
5. `channel_eigen_of_rate`, `channel_rate_of_eigen_le_iff`: s = rho^2 on the decaying part, via `norm_pow_le_of_energy`, as the head says.
6. Wall: `halfJ_channel_wall` states exactly what the head lists (eigenvalue bound at most 1/4, 1/2 an eigenvalue, `diag(0,1,0)` decaying, generalized eigenvector, not an eigenvector, no `C`); `channel_rate_of_eigen_le_needs_jordan` is the correct negation of `channel_rate_of_eigen_le` without `hsemi` at `s = 1/4`. The existential `C` is over all reals, so the wall holds with no sign assumption.
7. `halfJChannel` is `classicalChannel halfJ_stochastic`; the Kraus operators `sqrt(P i j) |j><i|` in the head match `classicalKraus`; `halfJChannel_adjoint` is by `classical_adjoint_apply`.
8. Explicit constants (a): `mass_off_le_one_sub_pow`, `mass_off_card_le_path`, `mass_off_path_rate`, `mass_off_path_geometric` and `mass_off_minPos_rate` match the head, including the natural-number quotient and the real power `c^(1/N)`.
9. `minPos`: positive, below every positive entry, <= 1 under `Stochastic P`. The "1 if none" clause is honest; the default is irrelevant for nonempty stochastic `P`.
10. (b) `sqLimit_sub_le`, `gaps_remainder_le_mass_off` (no reachability), `gaps_sum_path_rate` (any limit `L` of the partial sums; applies to `gaps_sum_tendsto_absorbed`, which exists in LocksAndSpread with the right shape) and `absorb_remainder_le_mass_off`: statements agree with the head; `K = (M - m)^2/4` is explicit, as the brief asked.
11. Nothing is vacuous: the hypotheses (`hreach`, `hp`, `hc`, the certificate premises) are satisfiable, and `p = 0` gives the trivial bound `1`, which the head's "below every positive entry" allows without hiding.
12. Axioms: `AxiomsRateEnds.lean` has 43 `#print axioms`, the log has 43 results, the file has 43 theorem/def declarations, all depending on at most `propext`, `Classical.choice`, `Quot.sound`, as the head claims; no `sorry` in RateEnds.lean.
13. Names cited in the head all exist in the file or in GeometricRate/Locks/Kraus files (`halfJ_boundary_wall`, `channel_rate`, `mass_off_card_rate`, `norm_pow_apply_le_of_step` mentioned only in the reader's comparison).
