# Pre-Registered Protocol: HA2-T1 stress lab (`t1_negative_aesthetics`, Row HA2, `v1.0.0`)

1. **Purpose.** This is the empirical (`用 ▷`) stress test beside the Lean module
   `AestheticCognitionMirror/NegativeAestheticsAndRupture.lean`. It randomizes what the four
   theorems quantify over (headrooms, push sizes, landscapes, shock sequences, perturbations), adds
   noise the theorems leave out, and tests one pre-registered failure wall the theorems do not cover.
   A pass shows only that the simulated mechanisms behave as the theorems say under these
   randomizations. It does not show that any real feeling, artwork or AI system meets the premises
   (Rule 2, `验 ⊭`).
2. **Seeds (disjoint).** Held-out runs use `75101..75180` (`N = 80` per arm; the same seeds are
   paired across arms within a hypothesis, and each (hypothesis, arm, seed) has its own
   string-seeded RNG). Unit tests use `98101..98104`. Thresholds were set once from a calibration
   run on `99001..99200` before freezing. Calibration rates: H1 all mechanism rates `1.0 / 0.0`
   as designed; H2 funded crossing `0.855`; WALL-T1 low/high variance breach `0.00 / 0.62`.
   Calibration numbers are not results.
3. **Hypotheses and thresholds** (frozen in `FREEZE-SPEC.json`; one-sided Fisher exact `p < 1e-10`
   for the stated contrast):
   - **H1 — satiation sandwich** (`satiation_repulsion_escapes_tong_vs_luan`). `ZeroRepulsion`
     stays at diversity 1 without breach (`≥ 0.95`); `BoundedRepulsion` (push `1..headroom-1`, jitter
     clipped to the headroom) reaches diversity `≥ 10` in 60 steps without breach (`≥ 0.90`, breach
     rate `0`); `ExcessRepulsion` (push above headroom) breaches and stays below the floor (`≥ 0.95`).
     Contrast: `He` rate, bounded vs. zero.
   - **H2 — monotone trap vs. dissonant excursion** (`monotone_consonance_trapped_vs_dissonant_excursion`).
     Random V-barrier landscapes. `MonotoneClimber` crosses at rate `0`; `FundedExcursion` (budget
     `depth..depth+3`, 10% random dither) crosses at `≥ 0.70` and always keeps the floor;
     `UnfundedExcursion` (budget below depth) crosses at rate `0`. Contrast: crossing, funded vs.
     monotone.
   - **H3 — trauma margin** (`excursion_exceeding_headroom_causes_irreversible_trauma`). Shocks
     always within headroom leave the reserve intact (`1.0`); a first shock above headroom leaves the
     reserve below the floor at every later step under later random shocks (`1.0`). Contrast:
     persistent breach vs. any loss under sub-headroom shocks.
   - **H4 — wabi-sabi slack** (`wabi_sabi_asymmetry_preserves_slack_and_open_future`).
     `WabiSabi` (slack `2..5`) survives 50 perturbations in `{0,1,2}` (`≥ 0.95`) with mean co-creation
     acceptance `≥ 0.5`; `DeadPerfection` (slack 0) survives `≤ 0.05` with acceptance `0`;
     `ChaoticBreakdown` survives `0`. Contrast: survival, wabi vs. dead.
   - **WALL-T1 — stochastic overload (pre-registered failure wall).** An excursion is planned
     inside the headroom (margin 1 or 2), then each barrier step's draw is raised by the positive
     part of a rounded Gaussian external shock that the guard cannot refuse. Low variance
     (`σ = 0.3`) breaches `≤ 0.10`; high variance (`σ = 3.0`) breaches `≥ 0.45`. Contrast: breach,
     high vs. low. Its verdict is `WALL CONFIRMED` when this holds: the Lean sub-headroom guarantee
     bounds the *realized* draw only, and a plan's margin does not survive external shock variance.
4. **No post-hoc editing.** After the held-out run, `FREEZE-SPEC.json` and the frozen files
   (`PROTOCOL.md`, `sim.py`, `run_lab.py`, `test_lab.py`) are not edited; `run_lab.py` refuses to
   run if their hashes differ. An `UNEXPECTED` verdict is reported verbatim in `RESULTS.md`, and any
   explanation goes in a separate post-hoc note.
5. **Reproduce.** From the repository root:
   `python3 -B -O experiments/aesthetic-cognition-mirror-lab/t1_negative_aesthetics/run_lab.py` and
   `python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t1_negative_aesthetics -v`.
