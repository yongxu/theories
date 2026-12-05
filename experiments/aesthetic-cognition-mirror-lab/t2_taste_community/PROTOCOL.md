# Pre-Registered Protocol: HA2-T2 stress lab (`t2_taste_community`, Row HA2, `v1.0.0`)

1. **Purpose.** This is the empirical (`用 ▷`) stress test beside the Lean module
   `AestheticCognitionMirror/TasteCommunityAndStyleEvolution.lean`. It randomizes what the theorems
   quantify over (community sizes, starting styles, vote functions, craft costs, headrooms, the
   matched consensus surface), adds noise the theorems leave out (unpaid mutation noise,
   time-varying audience votes, headroom jitter, a bank of 67 surface judges), and tests one
   pre-registered failure wall the theorems do not cover. A pass shows only that the simulated
   mechanisms behave as the theorems say under these randomizations. It does not show that any real
   art world, platform, critic culture or recommender meets the premises (Rule 2, `验 ⊭`).
2. **Seeds (disjoint).** Held-out runs use `75201..75280` (`N = 80` per arm; the same seeds are
   paired across arms within a hypothesis, and each (hypothesis, arm, seed) has its own
   string-seeded RNG). Unit tests use `98201..98204`. Thresholds were set once from a calibration
   run on `99201..99400` before freezing. Calibration rates: every mechanism rate of H-T2-1..H-T2-4
   came out `1.0 / 0.0` as designed; WALL-T2 small-sample hype pass `0.51`, large-sample hype pass
   `0.00`, small-sample genuine false-flag `0.04`, cost-paying probe pass `1.00`. Calibration
   numbers are not results.
3. **Hypotheses and thresholds** (frozen in `FREEZE-SPEC.json`; one-sided Fisher exact
   `p < 1e-10` for the stated contrast unless noted):
   - **H-T2-1 — four-regime cycle** (`cultural_four_regime_cycle_inhabited`,
     `cheap_imitation_lands_in_kitsch`, `kitsch_exits_only_by_costly_diagonal_lift`). A
     12–40-creator community starts avant-garde (2–4 new styles, no endorsement); critic uptake
     (probability `0.3..0.8` per round, only when its guard holds), cheap imitation (`0.2..0.6`),
     diagonal lift attempts (`0.2..0.6`, cost `1..headroom`, paid only from reserve), unpaid
     mutation noise (`0.05..0.25`), 80 rounds. `WithDiagonalLift`: full cycle
     `AvantGarde → Canon → KitschInflation → DiagonalBreakthrough → Canon` `≥ 0.90`, sustained
     recovery after kitsch (a non-top style live `≥ 3` consecutive rounds) `≥ 0.90`, every kitsch
     exit a paid lift with `1 ≤ cost ≤ reserve` (`= 1.0`); avant-garde fails the coarse canon count
     while carrying novelty (`= 1.0`, both arms). `NoDiagonalLift`: reaches kitsch `≥ 0.90`, sustained
     recovery `≤ 0.0` despite mutation noise. Contrast: sustained recovery, lift vs. no lift.
   - **H-T2-2 — popularity collapse** (`popularity_imitation_collapses_canon_to_kitsch`). 5–60
     creators with random styles, a random base vote per template plus fresh audience noise each
     round (`0..20`; the theorem's vote function is fixed, so this is beyond its premise), 40 rounds.
     `PopularityFollower`: diversity `≤ 1` from step 1, never rising, novelty residual `0` at every
     step (`≥ 0.99`), reserve never below its start (`= 1.0`). `CostlyDiagonal` (cost within
     headroom): collapse `≤ 0.01`, plural and novel at every step `≥ 0.99`. Contrast: collapse,
     popularity vs. costly.
   - **H-T2-3 — costly canon within headroom**
     (`costly_signal_and_diagonal_lift_preserves_plural_canon`). Headroom `2..10` with per-round
     jitter `0..3`. `CostFitsHeadroom`: cost `1..h`, jitter clipped so `cost ≤ headroom_t` every round
     (premise kept): plural and viable (`≥ 2` styles and next cost affordable) at every one of 100
     rounds `≥ 0.99`, novelty residual `1` at every round `≥ 0.99`. `CostExceedsHeadroom`: cost
     `h+1..2h+1`, headroom clipped below cost every round (premise broken); a creator who cannot pay
     falls back to cheap imitation: plural-viable throughout `≤ 0.05`, some round collapsed to one
     style `≥ 0.95`. Contrast: plural-viable, fits vs. exceeds.
   - **H-T2-4 — hype indistinguishability** (`popularity_consensus_blind_to_hype_bubble`,
     `grounded_probe_separates_hype_bubble`). Random surface (votes `50..500`, endorsements `1..10`,
     diversity `2..8`) shared exactly by a grounded renewal and a sybil-matched bubble.
     `SurfaceJudges`: 64 random linear threshold judges plus 3 fixed judges (one non-monotone); any
     judge separating the pair `≤ 0.0`; any judge right on both `≤ 0.0`. `GroundingProbe`: right on
     both `≥ 0.99`. Contrast: right on both, probe vs. surface.
   - **WALL-T2 — finite consensus monitors and purchasable cost** (no Lean anchor). A genuine
     audience of 60–120 independent voters (like-probabilities `0.2..0.8`) and a sybil fleet of the
     same size with a shared per-round latent shift `±d`, `d ∈ [0.03, 0.06]` (correlated but
     mimicking the mean). The monitor reads `k` rounds of vote totals and flags when the dispersion
     index (sample variance over `m(1 − m/n)`) exceeds `1 + 1.645·sqrt(2/(k − 1))`.
     `SmallSampleMonitor` (`k = 12`): hype passes `≥ 0.35`. `LargeSampleMonitor` (`k = 400`): hype
     passes `≤ 0.10`. `CostPayingSybil`: an operator whose budget covers the probe's required cost
     and who reports an open port passes the grounding probe `≥ 0.95` (a construction: it shows the
     probe's separation rests on the paid cost being irreproducible). Contrast: hype pass, small vs.
     large sample, `p < 1e-6`. Verdict `WALL CONFIRMED` if all hold.
4. **Order.** Calibration once on `99201..99400`; thresholds and this protocol written; sha256 of
   `PROTOCOL.md`, `sim.py`, `run_lab.py`, `test_lab.py` frozen into `FREEZE-SPEC.json`; then one
   held-out run (`run_lab.py` refuses to run if a frozen file changed). Results are reported as they
   come, including any `UNEXPECTED`; frozen files are not edited after the held-out run.
5. **What a pass does not show.** That cultures cycle, that popularity is the only imitation
   mechanism, that real craft costs are irreproducible, or that any monitor of real audiences has
   the dispersion profile simulated here. Nothing here is normative (`独 ⊭`).

Run from the repository root:

```
python3 -B -O experiments/aesthetic-cognition-mirror-lab/t2_taste_community/run_lab.py
python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t2_taste_community -v
```
