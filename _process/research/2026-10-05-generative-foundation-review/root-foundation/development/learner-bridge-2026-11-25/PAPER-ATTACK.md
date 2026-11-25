# Paper Attack — Why the B1 Contraction Tube Is Vacuous, What Replaces It, and What Cannot

*AI-written (Track 3, 25 November 2026): Claude Opus (this session) with an independent read-only attack by
Codex `gpt-6.2-astra` at effort `ultra` (`cx --fresh`, session `01a21284-fa64-7490-a144-f795837977be`,
432 s). Every number below marked **exploratory** was computed after the fact on the frozen `init` /
`ckpt_0` / `ckpt_1` kernels of the [real-learner B1 study](../dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md);
it is a paper diagnosis, not a prospective test. The prospective test is Phase 2
([PROTOCOL.md](PROTOCOL.md), once written). Nothing here is proved until the Lean of Phase 2 passes its
checker; the statements below say what is to be proved.*

## 0. Verdict (for the coordinator)

**Not a re-plan trigger.** Both halves exist and fit inside `ObservationalFidelity` (a new Part 6,
no `Becoming/*.lean` or Mathlib change; a scratch mirror already compiles with `0` `sorry` in Part 6):

1. **Sharp impossibility (why B1 failed).** On any kernel with an absorbing cemetery, the global
   Dobrushin coefficient *equals* the maximal survival mass. So `ε_m + α_m < 1` holds **iff** every
   start dies within `m` steps with probability above `ε_m`: the global tube is certified only by
   death. This is not specific to policy gradient. On B1 it is structural: `ε · (max lifetime)` is
   `≈ 2.0` (mode 1) and `≈ 1.0` (mode 2) for `init`, `ckpt_0` and `ckpt_1` alike — training does not
   move it, because the H-fiber defect is proportional to the hazard and the lifetime to its inverse.
2. **A genuinely non-vacuous all-horizon bound on the exact chain.** The *signed defect-support
   Dobrushin-sum tube* needs no `α < 1`: it propagates each step's aggregated (signed) defect only
   along pairs of macro states where defects actually live. On B1 those are live states only (`1, 2,
   H`), never the cemetery, and the two H-fiber defects cancel in sign. Exploratory (400-step scan;
   later certified all-horizon in Phase 2 [RESULTS.md](RESULTS.md)): peak `≤ 0.34` in all 18
   (learner, schedule, start) cells, within `0–25 %` of the true peak, `0` violations, exact-tight
   from start 3 under mode 1.
3. **Sharpness of the replacement.** When the defect direction does point into the cemetery (an
   immortal micro read by a mortal macro), the same tube is attained with equality for every `n`,
   `ε_m + α_m = 1` at every grain, and the error exceeds every `η < 1`. So the improvement comes
   from *where* the defect lives, not from a better constant.

## 1. Diagnosis: the cemetery identity

**To prove (`cemetery_dobrushin_eq_max_survival`, `cemetery_contraction_iff_death`).** Let `L` be a
finite kernel with `L c = δ_c`. Then for every row `o`, `TV(L o, L c) = 1 − (L o)(c)`, and every pair
satisfies `TV(L o, L o') ≤ max(1 − (L o)(c), 1 − (L o')(c))` (common overlap at `c`). Hence
`max_{o,o'} TV = 1 − min_o (L o)(c)`, and for any `α` bounding all row pairs, `ε + α < 1 ⇒ ∀ o, ε < (L o)(c)`;
conversely a death floor `s ≤ (L o)(c)` gives `α = 1 − s`. Applied to the `m`-block kernel (any
product of kernels fixing `δ_c`, as Astra noted), this is exactly the B1 criterion.

**How it reads on B1 (exploratory, exact kernels from [finite_paced.py](../dual-track-waves-2026-11-24/real-learner-b1-b2-b3/finite_paced.py)).**
Restraint keeps `x`; the aggressive action moves `x → max(0, x − j)`. Nothing dies in one step from
`H = {3, 4}`, so `α_1 = 1` exactly; with `q ≈ 0.955` death from `H` needs several aggressive steps, so
`α_8 = 0.9979` is just the 8-step survival from `H`. Under mode 1, state `4` transitions `4 → 3 ∈ H`
or stays at `4 ∈ H`, so only micro state `3` leaves `H` in one step (to `2` w.p. `r_3 = 1 − q(3)`),
giving H-fiber midpoint defect `ε = r_3/2 ≈ 0.0224` (whereas mode 2 moves `4 → 2` and `3 → 1`,
giving `max(r_3, r_4)/2 ≈ 0.0228`); meanwhile the mode-1 macro lifetime from `H` is
`2/r_3 + 1/r_2 + 1/r_1 ≈ 90.45` steps, so `ε · Σ_k α(L^k) ≈ 2.03` (and `≈ 1.03` under mode 2).
The same two numbers (`2.00–2.03`, `1.00–1.03`) come out for `init` (`ε = 0.29`) and `ckpt_0`
(`ε = 0.18`). Astra: the criterion does become true at large blocks (`m = 128`: top survival `0.175`
micro / `0.201` macro, `ε_128 + α_128 < 0.403`) — once most of every start is dead, which is the
identity's prediction, not a rescue.

## 2. The replacement: signed defect-support Dobrushin-sum tube

**To prove (`aggregated_defect_support_tube`).** For micro `K`, macro `L`, map `f`, start `p0` with
`λ0 = f_* p0`, let `p_s = K^s p0` and the aggregated signed defect
`a_s = TV(f_*(K p_s), L(f_* p_s))`. Let `Pos` / `Neg` be the macro states where some one-step row
defect `f_* K u − L(f u)` is positive / negative. If `β k ≥ 0` bounds `TV(L^k δ_o, L^k δ_o')` for all
`o ∈ Pos`, `o' ∈ Neg`, then for every `n`
`TV(f_* K^n p0, L^n λ0) ≤ Σ_{s<n} a_s · β(n − 1 − s)`.
Proof route (by induction on `n`, shifting the start): triangle through `L^n(f_* K p0)`; the new
term is a `β n`-contraction of the one-step defect, using a *support-restricted* Dobrushin lemma
(`tvDist_pushKernel_dobrushin_supp`: only pairs `(o, o')` with `μ(o) > ν(o)` and `ν(o') > μ(o')` need a
bound) and linearity of iteration (`iterKernel L n μ = pushKernel (powKernel L n) μ`). Corollaries:
`a_s ≤ Σ_u p_s(u) rowDefect(u)` (occupation form) `≤ ε` (uniform form `ε Σ_{k<n} β k`). A switched
version for any common mode word (`seqIter`, `β = 1`, plus `TV(f_*p0, λ0)`) gives
`d_n ≤ d_0 + Σ_{s<n} a_s`.

**Exploratory numbers (frozen kernels, 400-step scan, exact-defect floats; certified all-horizon in Phase 2 [RESULTS.md](RESULTS.md)).**

| Learner | Schedule | Start | true peak (`n ≤ 400`) | signed tube peak | `Σ a_s` (`β = 1`) | uniform `ε Σ β` | global `ε Σ S*` |
|---|---|---:|---:|---:|---:|---:|---:|
| `ckpt_1` | `1^∞` | 3 | 0.254 | **0.254** | 0.500 | 1.468 | 2.026 |
| `ckpt_1` | `1^∞` | 4 | 0.142 | **0.157** | 0.378 | 1.468 | 2.026 |
| `ckpt_1` | `2^∞` | 3 | 0.196 | **0.244** | 0.509 | 0.803 | 1.027 |
| `ckpt_1` | `(12)^∞` (2-blocks) | 4 | 0.098 | **0.115** | 0.157 | 0.663 | — |
| `ckpt_0` | `1^∞` | 4 | 0.197 | **0.227** | 0.463 | 1.530 | 2.009 |
| `init` | `1^∞` | 4 | 0.292 | **0.336** | 0.584 | 1.603 | 2.003 |

(All 18 cells: signed tube `0.115–0.336`, `0` violations against the exact `d_n`.) Astra derived the
`β = 1` signed form analytically for *every* mode word from matched starts: `d_n < 0.578`, from
`e_j(3) = −e_j(4)` (the fiber average makes the two H defects exact negatives).

**What this does and does not give (Rule 1).** `a_s` is computed from the micro law; the tube says
*which* quantities control the macro error (defect where the system is, propagated only along the
directions defects take), not a micro-free certificate. The micro-free corollary (uniform `ε Σ β`) is
still vacuous all-horizon under mode 1 (`1.47–1.60`) and non-vacuous under mode 2 (`0.80–0.83`). The
kernels are frozen: B2 Arm C showed online updates move `q`, and all-horizon iteration extrapolates
past the 64-step episode.

## 3. Sharpness and what is impossible

**To prove (`cemetery_direction_tube_attained`).** `U = Unit`, `K = id`, `f ≡ false`,
`L = sharpBoolKernel ε (1 − ε)` (so `L true = δ_true`, absorbing). Then `false ∈ Pos`, `true ∈ Neg`,
`β k = TV(L^k false, L^k true) = (1 − ε)^k`, `a_s = ε` for all `s`, and
`d_n = 1 − (1 − ε)^n = Σ_{s<n} ε (1 − ε)^{n−1−s}` (equality); at every grain `m`,
`ε_m + α_m = 1`; and `∀ η < 1, ∃ n, d_n > η`. This is an **attainment witness** showing that a
cemetery-directed defect *can* saturate the `(ε, β)` tube all the way to `1` (whenever `L` decays
geometrically at rate `1 − ε`, so `ε Σ β_k = 1`); it does *not* claim every cemetery-directed defect
forces error `→ 1` (for example, a macro kernel sending every state to the cemetery in one step has
`β_0 = 1` and `β_k = 0` for `k ≥ 1`, giving `d_n ≤ ε < 1`). On B1 the defects never touch the
cemetery, avoiding this geometric saturation direction.

**Argued, not to be proved here (Astra).** With only `ε` and a macro lifetime cap `T`, the strict
minimax threshold for an all-horizon bound `< 1` is `εT < 1` (necessity: hazard `1/T`); richer
summaries defeat it (a deterministic `M`-step countdown forgets its start, `d_n ≤ 1 − (1−ε)^{min(n,M)}`
even when `εM > 1`). For upper bounds `(ε, α < 1)` the worst case `sup_n d_n = min(1, ε/(1−α))` is
attained in supremum by the existing `sharp_oplax_dobrushin_attainment`.

Not pursued: Birkhoff–Hopf contraction of survival-conditioned laws (heavy Lean; Astra: under mode 2
the surviving rows from `1` and `2` stay disjoint, so live normalization buys little here); fixed-mode
spectral gaps (no switched estimate).

## 4. Real trajectories into `trajectory_audit.py` without faking premises

- One stream = one premise fixed in code before the audited run, whose **conditional-at-every-step**
  null is exactly the premise (`betting_kt` / `dyadic_mixture`: `E[X_t | F_{t−1}] ≤ p0`;
  `bounded_mean_bet`: `mu0` on `[lower, upper]`; `exact_lr`: specified `p0_probs` vs `p1_probs`).
- Cells, transforms, thresholds, eligibility and seed order frozen before evaluation; audited seeds
  disjoint from any seed used to pick thresholds; per-stream `alpha` allocated so `Σ α_i ≤ α_family`
  (the top-level `alpha` is copied to every stream, so report Bonferroni survivors).
- `step_ids`, `headrooms`, `collapsed_flags` on the physical clock of the run, so
  `refuted_before_collapse` means something; a crossing that spans seeds has no within-run warning time.
  A hazard premise is refutable only at/after collapse events — a structural limit, not a guard success.
- `CONE_UNREFUTABLE_BLIND_SPOT` only with a scoped `blind_channel`, `hidden_state_or_witness`, a
  measured `indistinguishable_tv`, and a `required_external_probe` (e.g. B5 `lag = 8`, `J = 0.000`);
  missing logs alone establish neither bucket. `ARCH_ENFORCED` only for code-structural facts (the
  hard mask, the serialized one-surge-per-epoch branch) with their `scope_condition`.
- B4 trigger totals lack chronology (B5 has `first_alert`, `collapse_t`); LA4 stores DP probabilities,
  not ordered seasons, so it cannot be replayed as a stream without a fresh season run (and it is
  numpy-based while the runtime is stdlib-only) — skipped, said so.

## 5. Overclaim risks to keep out of Phase 2

1. Reading the cemetery identity as "contraction is impossible": it says the *global* criterion
   needs death; a particular comparison can still have small error.
2. Reading eventual agreement in death (large `m`) as timely protection.
3. Reading the signed tube as a micro-free certificate (it uses `a_s` from the micro law) or as
   covering online learning (frozen kernels only).
4. Transferring the worst-case witness to a known kernel, or the B1 invariant `ε·L* ≈ 2` to other envs.
5. Treating non-crossing or empirical `J = 0` as identification; overall verdict stays
   `NEVER_CERTIFIED_BY_FINITE_LOGS`.

## 6. Phase 2 plan

- **Lean** (`ObservationalFidelity` Part 6; `QuantitativeTransfer` re-checked only because it imports
  it): `tvDist_le_one`, `tvDist_diracDist_eq`, `tvDist_le_one_sub_min`,
  `cemetery_dobrushin_eq_max_survival`, `cemetery_contraction_iff_death`,
  `tvDist_pushKernel_dobrushin_supp`, `powKernel` + `iterKernel_eq_pushKernel_powKernel`,
  `DefectPos`/`DefectNeg` + `defect_support_of_aggregate`, `tvDist_one_step_defect`, `aggDefect`,
  `occDefect`, `aggregated_defect_support_tube`, `occupation_defect_support_tube`,
  `uniform_defect_support_tube`, `seqIter` + `switched_aggregated_defect_bound`,
  `cemetery_direction_tube_attained`.
- **Prospective CPU study** here: fresh `ReinforcePolicy(6, 4, 2)` learners on new training seeds and
  episode counts (read-only imports), `predict → SHA-256 → evaluate`; predictions written before
  evaluation, failures kept.
- **Runtime**: `audit-real` adapter on fresh-seed B5 trajectories (helper `t3-runtime-adapter`),
  `REAL-TRAJECTORY-AUDIT.md`.
