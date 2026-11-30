# RateEnds, second read

*Recovered from the reader’s structured report. Field values below are verbatim.*

## Finding 1

**severity**

medium

**where**

RateEnds.lean lines 40-41 (head, chain bullet): 'At `s = 0` this covers `GeometricRate`'s `shift3_boundary_wall` (a decaying Jordan block at `0`)'

**sentence**

At `s = 0` this covers `GeometricRate`'s `shift3_boundary_wall` (a decaying Jordan block at `0`)

**lean**

chain_rate_iff (line ~364) is proved for every P and 0 ≤ s, so s = 0 is a case. No theorem in the file or its imports applies it to shift3. shift3_boundary_wall is a separate GeometricRate theorem proved by direct computation. To get it from chain_rate_iff one would also have to show that shift3's decaying part holds a generalized eigenvector at modulus 0 that is not an eigenvector. That is not proved here. The implementer's summary says the head's 'covers' is an instance reading and lists 'no theorem restates shift3' under not-reached, but the head's 'What is not reached' (i)-(iv) has no such sentence. So the head states the reading as a fact and the not-reached list does not flag it.

**fix**

Reword to: 'At s = 0 the equivalence is the general form of the failure shown in shift3_boundary_wall (its chain has the Jordan pair (0,1,0) -> (1,0,0) at modulus 0); no theorem here derives shift3_boundary_wall from chain_rate_iff.' Add this to 'What is not reached'. Theorem that would close it: `theorem shift3_not_rate_via_iff : ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ g, (∀ i, Tendsto (fun n => avgPow shift3 n g i) atTop (𝓝 0)) → ∀ n i, |avgPow shift3 n g i| ≤ C * 0 ^ n * ‖g‖`. Proof: apply (chain_rate_iff shift3 le_rfl).mp, take the second component at μ = 0, and exhibit v = ![0,1,0] in decayingOf and in maxGenEigenspace 0 with avgLinC shift3 v ≠ 0.

## Finding 2

**severity**

low

**where**

RateEnds.lean lines 107-108 (head 3(a)) and the docstring of mass_off_path_rate_pred (~line 1007): 'better in base and exponent' / 'Both the base and the exponent improve on `mass_off_path_rate`'

**sentence**

`(Pⁿ off) i ≤ (1 - p^{N-1}) ^ (n / (N - 1))`, better in base and exponent

**lean**

mass_off_path_rate_pred proves only the inequality. The comparison with mass_off_path_rate is not a theorem. It also fails at N = 1. There Lean's n / 0 = 0, so the bound is (1 - p^0)^0 = 0^0 = 1, while mass_off_path_rate gives (1 - p)^n, which is 0 for n ≥ 1 when p = 1. The exponent n/(N-1) is below n/N, not above, at N = 1. For N ≥ 2 the exponent does improve. The base improves only if p ≤ 1, which is not a premise (it follows from minPos_le_one, or from a positive entry existing when p is below it). The docstring does say 'at N = 1 it reads ≤ 1', but the same docstring then calls the improvement unconditional.

**fix**

Write 'for N ≥ 2 and p ≤ 1 (for example p = minPos P) both the base and the exponent are at least as good as in mass_off_path_rate; at N = 1 the quotient n/0 is 0 in Lean and the bound is the trivial ≤ 1, weaker than mass_off_path_rate'. Or prove the comparison: `theorem mass_off_path_rate_pred_le (hN : 2 ≤ card ι) (hp1 : p ≤ 1) ... : (1 - p^(N-1))^(n/(N-1)) ≤ (1 - p^N)^(n/N)`.

## Finding 3

**severity**

low

**where**

RateEnds.lean chain_rate_set_iff (~line 400) and channel_rate_set_iff (~line 585); head lines 52-57

**sentence**

With `μ₀` an eigenvalue inside the circle of largest modulus there ... the rates `s ≥ 0` are `(ρ*, ∞)` ... or `[ρ*, ∞)`

**lean**

Both set theorems assume hev₀ and h₀, so an eigenvalue inside the circle exists. The head does state this premise. It does not say what the set of rates is when no eigenvalue lies inside the circle (for example the identity chain, or any chain whose decaying part is {0}). That case is within reach of chain_rate_iff. A decaying part with no eigenvalue inside the circle is {0}: a nonzero decaying v would give an eigenvector in the invariant decaying part, hence an eigenvalue with ‖μ‖ < 1 by norm_lt_one_of_mem_decayingOf_of_eigen. Then conditions (i) and (ii) hold vacuously and every s ≥ 0 is a rate. This is not stated or marked not reached.

**fix**

Add a head line: 'with no eigenvalue inside the circle the set of rates is not described here (it is all of [0, ∞), not proved)'. Or add `theorem chain_rate_of_no_eigen_inside (P) (h : ∀ μ, (avgLinC P).HasEigenvalue μ → ¬ ‖μ‖ < 1) {s} (hs : 0 ≤ s) : ∃ C, 0 ≤ C ∧ ∀ g, ... |avgPow P n g i| ≤ C * s ^ n * ‖g‖`, with the channel analogue, via chain_rate_iff and exists_eigen_of_restrict.

## Finding 4

**severity**

low

**where**

RateEnds.lean docstring of halfJChannel_eigen_le (~line 686)

**sentence**

Every eigenvalue of the dual map of `halfJChannel` inside the unit circle has modulus at most `1 / 2`

**lean**

The statement is `‖μ‖ ^ 2 ≤ 1 / 4`. This is equivalent for ‖μ‖ ≥ 0, but the docstring names a different quantity. 'it is `0` (off-diagonal matrices)' is also loose: the proof takes μ = 0 as a case with no eigenvector described, and otherwise reduces to an eigenvalue of halfJ.

**fix**

'... has `‖μ‖² ≤ 1 / 4` (modulus at most `1 / 2`): it is `0`, or an eigenvalue of `halfJ` inside the circle, which is `1 / 2` (`halfJ_boundary_wall`)'.

## Finding 5

**severity**

low

**where**

RateEnds.lean lines 20-21 (head, jordan_pair_eq_zero bullet)

**sentence**

`w = 0` (for `ρ > 0`, else `k ‖w‖ ≤ ρ M + ρ ‖u‖` for every `k`; for `ρ = 0`, `w = T u = 0`)

**lean**

The 'else' is ambiguous. Read as written, it says that for ρ > 0 either w = 0 or the displayed inequality holds. The inequality is in fact true for every w, and w = 0 follows by contradiction because it fails for large k when w ≠ 0. The theorem statement and its docstring are right.

**fix**

'`w = 0`: for `ρ > 0` the inequality `k ‖w‖ ≤ ρ M + ρ ‖u‖` holds for every `k`, which forces `w = 0`; for `ρ = 0`, `w = T u = 0`'.

## right

1. All seven READ-1 findings were answered as the implementer says, and the Lean was pushed to the end each time. (1) chain_rate_iff and channel_rate_iff are full equivalences with no heig premise, and chain_rate_set_iff and channel_rate_set_iff prove the set statement. (2) rho = 0 is covered by jordan_pair_eq_zero (0 ≤ ρ) and by apply_eq_zero_of_eigen_zero and exists_bound_zero_of_eigen. (3) Every theorem and def in the file has a docstring; my awk pass found none without. (4) hp1 is gone from mass_off_path_rate, mass_off_path_geometric and gaps_sum_path_rate. (5) The N-1 sharpening is proved (subset_card_pred_of_mono, mass_off_card_pred_lt_one, mass_off_card_pred_le_path). (6) halfJ_iterate_D, halfJ_iterate_energy and halfJ_channel_wall_energy compute the iterates. (7) exists_channel_certificate_of_pos is added.
2. Axioms: AxiomsRateEnds.lean has 64 #print axioms, and the log has 64 results. The names match the 64 theorem/def declarations exactly (diff of the two sorted name lists is empty). All depend on at most propext, Classical.choice, Quot.sound. Three log lines wrap across lines but are complete. There is no sorryAx and no ofReduceBool, and no sorry or axiom keyword in RateEnds.lean. RateEnds.log is empty and runs.log shows exit 0 for both files.
3. The necessity chain matches the head. smul_pow_apply_of_jordan, jordan_pair_eq_zero, eigen_of_pointwise_bound and eigen_of_rate need no finite dimension, take 0 ≤ ρ, and match the docstring inequality. The rho = 0 branch (w = T u = 0) is correct.
4. The sufficiency extensions exists_bound_of_eigen_le' and exists_bound_of_eigen_le_of_invariant' hold for 0 ≤ ρ and match their docstrings (heig over eigenvectors in W with x ≠ 0). The whole-space and subspace iffs state exactly what the head says.
5. chain_rate_iff and channel_rate_iff match the head: no side premise, every 0 ≤ s. The forward direction uses chain_rate_ge_of_eigen / rate_ge_of_eigen (both in GeometricRate) with chain_eigen_of_rate / channel_eigen_of_rate. The backward direction uses the primed sufficiency theorems. The channel version uses ‖μ‖² throughout, as the head says.
6. In chain_rate_set_iff and channel_rate_set_iff the strict case calls chain_rate_of_eigen_lt / channel_rate_of_eigen_lt, which need 0 < s. That holds because s > ‖μ₀‖ ≥ 0. The equality case goes through the iff. The head's 'also at ρ* = 0' is right.
7. The channel wall is rightly built. halfJ_channel_wall states eigenvalues ≤ 1/4 in squared modulus, 1/2 an eigenvalue, diag(0,1,0) decaying, generalized, not an eigenvector, and no C (with no sign condition on C). It is a corollary of channel_eigen_of_rate plus the Jordan pair, as the brief asked. channel_rate_of_eigen_le_needs_jordan is the exact negation of GeometricRate's channel_rate_of_eigen_le (same heig and hsemi shapes, 0 < s) at s = 1/4. halfJChannel is classicalChannel halfJ_stochastic, and halfJChannel_adjoint uses classical_adjoint_apply.
8. The computed iterates are consistent: (Φ*)^k diag(0,1,0) = diag(k/2^k, 1/2^k, 0), energy (k²+1)/4^k, and the ratio to (1/4)^k is k²+1. halfJ_channel_wall_energy is a genuine second proof, for the single matrix diag(0,1,0).
9. Brief item 3(a): mass_off_card_le_path, mass_off_path_rate and mass_off_path_geometric give (P^N off) i ≤ 1 - p^N and (1 - p^N)^(n/N), with the natural-number quotient and no existential constant. The head's 'p ≤ 1 is not a premise' is true as stated, because 0 ≤ 1 - p^N comes from avgPow_nonneg composed with mass_off_card_le_path. minPos is positive, below every positive entry, and ≤ 1 under Stochastic P; its docstring names the Stochastic premise.
10. Brief item 3(b): sqLimit_sub_le, gaps_remainder_le_mass_off (K = (M-m)²/4, no reachability) and gaps_sum_path_rate (any limit L, with 0 ≤ L - partial sum) match the head. gaps_sum_tendsto_absorbed exists at LocksAndSpread.lean:873. absorb_remainder_le_mass_off states two-sided bounds with no reachability, as its docstring says.
11. Brief item 3(c) and 'not reached': channel_rate_of_step matches its docstring (m ≥ 1, 0 < c ≤ 1, 0 ≤ M, a step bound only for s < m). exists_channel_certificate_of_pos and exists_channel_certificate are labelled existence statements from channel_rate, and the head says 'no explicit constant for any channel'. Not-reached (i) (no Kraus-only constant: spectral gap on the decaying part and Jordan-basis conditioning) and (ii) (no explicit constants without absorption) are precise. (iii) now says only that sharpness of 1-p^(N-1) is unstudied, which is honest.
12. Nothing is vacuous. The hypotheses hreach, hp, hc and the certificate premises are satisfiable, and p = 0 gives the trivial bound 1, which the docstrings allow. No theorem rests on a premise that cannot hold. The N = 1 case of the _pred results is the trivial ≤ 1 and is flagged in the docstring.
13. Every name cited in the head exists in RateEnds.lean or in GeometricRate, LocksAndSpread or the Kraus files: halfJ_boundary_wall, shift3_boundary_wall, chain_rate_ge_of_eigen, rate_ge_of_eigen, chain_rate_of_eigen_lt, channel_rate_of_eigen_lt, mass_off_le_pow_div, pow_div_le_root_pow, norm_lt_one_of_mem_decayingOf_of_eigen and classical_adjoint_apply.
14. The head's 'What is not reached' item (iv) is accurate: the necessity theorems are infinite-dimensional-safe, and the equivalences use finite dimension only through the sufficiency theorems.

## reportPath

/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/oe2-rate/READ-2.md
