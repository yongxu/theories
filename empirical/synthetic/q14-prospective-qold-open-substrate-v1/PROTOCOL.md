# PROTOCOL — `Q14-PROSPECTIVE-QOLD-OPEN-SUBSTRATE-V1`

- **Standing**: `author-built`. Both substrates are lattice ODEs written and integrated locally by the experiment author. Nothing here is `external-world` data.
- **What it cannot do**: it cannot reopen the positive half of `Q14`. `T1-09` gate `G3` (non-author generator) fails by construction, whatever the numbers say. `q14_positive_half_closed = false` under every verdict.
- **`L11`**: `docs/LOOP.md` says no further synthetic `Q14` modules should be added. This pilot adds no `.lean` file and no claim toward the positive half. It was assigned (swarm Track 2B) for two narrower jobs: (a) rehearse, end to end, the prospective `QOld`-before-run procedure that an `external-world` Gate-1 run would need; (b) check whether the `G4` test as `T1-09` words it ("QOld-colliding pairs that later split, and a fixed-QOld selector that fails") can tell an emerging distinction from one that was there all along and simply invisible to a coarse readout. Whether (b) justifies the run under `L11` is a judgement for Ren; it is flagged in the design note.

## 1. Original question and the two readings we must tell apart

`T1-09` ended `SUPPLY_LIMITED` (`0/10`): no public system pairs a readout `QOld` frozen *before* an innovation with later trajectories that `QOld` merges but that diverge in fate. One reason is retrospective contamination: once the innovation is known, any `QOld` we write is chosen in its light.

A prospective substrate lets us freeze `QOld` first. But two readings predict the same headline "QOld-colliding runs split, a raw-field observer beats the QOld observer":

- **Reading A (emergence)**: the dynamics *create* a new outcome-relevant degree of freedom after the baseline window (symmetry breaking, pulse replication, chaotic extinction), which the early readout cannot represent.
- **Reading B (coarse readout)**: any 4-number summary of a 48-cell field discards information. If the discarded part already decides fate, splits and a raw-observer advantage appear with no emergence at all.

They differ in *when* the outcome-relevant information first becomes readable from the full field. Under A it is not readable at `t = 0`. Under B it may be readable from the start. So the protocol runs the same pipeline on a negative control (Allee/Nagumo, §2.2) whose fate is written in its initial arrangement, and adds `H3`.

## 2. Substrates (`substrate.py`)

### 2.1 Gray-Scott (test substrate)

1D periodic Gray-Scott, `n = 48` cells, explicit Euler, Pearson's grid scaling (`Du = 0.2`, `Dv = 0.1`, `dt = 1`).

`u_t = Du u_xx − u v² + F(1 − u)`, `v_t = Dv v_xx + u v² − (F + k) v`.

- Four "worlds" `(F, k)` fixed for the whole run: `W1 (0.0367, 0.0649)`, `W2 (0.026, 0.051)`, `W3 (0.022, 0.061)`, `W4 (0.014, 0.047)`. They were recalled from memory of the replicating/chaotic region of Pearson (1993) and the Munafo catalogue and were **not** checked against this implementation before the freeze. Whatever they do is reported, including "nothing".
- Every seed starts from the same field: `u = 1, v = 0`, a central block of 6 cells at `u = 0.5, v = 0.25`, plus independent uniform `±0.01` noise per cell. During the run `v` is multiplied by `(1 + 0.02 ξ)` every 10 steps (`ξ` standard normal, seeded). `v = 0` stays absorbing, so extinction is permanent.
- No `if t == …`, no switch, no regime label, no outcome variable inside the integrator. `test_no_time_indexed_comparison_in_substrate` and `test_parameters_never_reassigned_inside_loops` check this on the AST.

### 2.2 Allee / Nagumo (negative control)

1D periodic `u_t = D u_xx + u(1 − u)(u − a)`, `D = 0.2`, `a = 0.45`, `dt = 1`, deterministic. The initial field is `clip01(m + A · z(x))`, with `m ~ U[0.25, 0.55]`, `A ~ U[0.05, 0.35]` and `z` a unit-variance random Fourier series over 12 modes. The model has no Turing instability and no pattern formation. Whether a region invades or dies is set by the initial arrangement, so its distinction is **pre-existing by construction**. Both observer slots receive `(u, u)`.

### 2.3 Labels (computed only at `t_end = 6000`)

- Gray-Scott: viable iff `mean(v) > 0.001` at `t_end`.
- Allee: viable iff `mean(u) > 0.5` at `t_end`.

## 3. `QOld`, frozen before any trajectory

`QOld(u, v) = (mean u, mean v, var u, var v)`: the summary a naive observer of a near-homogeneous early regime would pick. The quotient `QOLD_BIN` cuts each coordinate into tertiles. The cut points are fitted per condition from **training runs at baseline times `{0, 100, 200, 300}` only**: no labels, no later times, no held-out runs. A held-out state whose `QOld` falls outside the baseline range is counted under `outside_baseline_support`, a descriptive measure of how far later states leave the early regime.

## 4. Observers (all predict held-out viability from the state at time `t`)

All learned observers are 5-NN on z-scored features (z-scoring from training only). They see only the state at `t`, never `F`, `k`, the world id or any held-out label. `evaluate_condition` never reads held-out labels; `test_predictions_do_not_depend_on_heldout_labels` flips and deletes them and checks that predictions stay the same.

| Name | Features | Role |
|---|---|---|
| `MAJ` | none, training majority (tie → 0) | floor |
| `QOLD_BIN` | exact quotient cell lookup | the fixed quotient |
| `QOLD4` | `QOld` (4 dims) | fixed-QOld compressed observer (primary rival) |
| `SPEC4` | log mean power of `v` in dyadic wavenumber bands `[1],[2,3],[4..7],[8..24]` (4 dims) | **primary** task-agnostic raw-field observer |
| `SPEC_FULL` | log power of `v` at all 24 wavenumbers | secondary |
| `RAND4` | 4 seeded Gaussian projections of raw `(u, v)` (96 → 4) | matched-capacity random-feature rival |
| `RANDSPEC4` | 4 seeded Gaussian projections of the full log spectrum (24 → 4) | matched-input random-feature rival |

The dyadic bands are a generic multiscale descriptor and are not tuned to any Gray-Scott wavelength. They are still an author-chosen feature family, a menu in the `T1-09` sense. See §8.

## 5. Seeds and conditions

Per Gray-Scott world: 24 training seeds (`100000 + 1000w + i`) and 24 held-out seeds (`500000 + 1000w + i`). For the control: 24 training (`900000 + i`) and 24 held-out (`950000 + i`). Analysis is **within world**, so the world parameter cannot act as a hidden "distinction". A world (or the control) counts as **mixed** iff its *training* labels have minority `≥ 3/24`. Held-out labels are never used to select conditions. The pooled tests sum over the held-out runs of mixed Gray-Scott worlds; McNemar discordances are pooled as a stratified exact sign test.

## 6. Hypotheses and frozen decision rule

At `t_obs = 1500`, i.e. predicting 4500 steps ahead:

- **H1 (supply of `Ker(QOld)` splits)**: pooled held-out minority fraction `≥ 1/8`, *and* within-world `QOLD_BIN` split pairs `≥ 5`, *and* split pairs / colliding pairs `≥ 1/10`.
- **H2 (raw observer beats fixed readout)**: exact one-sided McNemar `SPEC4` vs `QOLD4` `p ≤ 1/20`, *and* `acc(SPEC4) ≥ acc(RAND4)`, *and* `acc(SPEC4) ≥ acc(RANDSPEC4)`, *and* `acc(SPEC4) > acc(MAJ)`.
- **H3 (no pre-existing readable distinction)**: at `t = 0`, `acc(SPEC4) − acc(MAJ) ≤ 1/8`.
- **Control false alarm**: the control is mixed and H1 ∧ H2 hold for it at `t = 300` (end of baseline) or `t = 1500`. **Control full pass**: false alarm ∧ control H3.

Verdict (`decide_verdict`):

1. `SUPPLY_LIMITED` if no Gray-Scott world is mixed, or pooled H1 fails.
2. else `DEFEATED` if H2 fails.
3. else `PASS` if Gray-Scott H3 passes **and** the control is mixed **and** the control does not reach a full pass.
4. else `MIXED`.

Pre-stated expectations, not used by the rule: the control is likely to raise a false alarm (Reading B is real) and to fail H3. Gray-Scott H3 is **structurally favoured**, because every seed starts from the same field up to `±0.01` noise. H3 therefore guards only against the control, not against the hidden world parameter; that is why the analysis is within world.

Also reported, descriptive only: accuracy profiles of all observers at `t ∈ {0, 300, 750, 1500, 3000}`, the `SPEC4` vs `QOLD_BIN` McNemar, per-world label counts and `outside_baseline_support`.

## 7. Freeze and single-shot procedure

1. Before the freeze, the only simulations were a timing/finiteness check on engineering seed `999999` (elapsed time and a finite flag printed, nothing else) and unit tests on tiny configurations with seeds `≥ 7000000`.
2. `python3 -B prospective_eval.py --write-freeze` writes `spec_sha256` and the SHA-256 of `PROTOCOL.md`, `substrate.py` and `prospective_eval.py` into `FREEZE-SPEC.json`. It refuses if `RESULTS.json` already exists.
3. The freeze is committed to git **before** the held-out run. That commit is the audit anchor.
4. `python3 -B prospective_eval.py --run` refuses on any lock mismatch, runs once and writes `RESULTS.json` together with `git HEAD` and whether the locked files are clean in git. A rerun only checks that the result reproduces exactly and never overwrites.
5. No threshold, world, seed or observer changes after the run. Any defect found later goes into an erratum. Any follow-up would be a new frozen version that cites this one.

## 8. Stop lines and known limits

- **Setup-level stop**: `SUPPLY_LIMITED` or `DEFEATED` ends this substrate line. We do not retune `(F, k)`, noise or horizons to manufacture splits. Even `PASS` does not license further synthetic `Q14` modules. The next step is the `external-world` protocol in `docs/design/Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md`, which needs Ren's authorisation.
- **The observers are a menu.** `SPEC4` beating `QOLD4` shows that one author-chosen feature family outranks another. It does not show that the *system* formed a distinction without a menu. Any distinction formation here is on the substrate side: pulses and extinctions that nobody scripted. The observers only measure it.
- **Author knowledge.** The `(F, k)` points come from literature the author remembers. "Blind" means the trajectories of *this implementation* were not inspected, not that the author has no priors about Gray-Scott.
- **Weak sense of genesis.** In the Gray-Scott runs, any distinction comes from injected noise amplified by the dynamics. That is physical information creation plus instability, not a new concept or function.
