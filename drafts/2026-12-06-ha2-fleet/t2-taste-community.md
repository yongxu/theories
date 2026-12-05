# HA2-T2 — Taste communities, kitsch inflation, costly canon, and the hype wall

*Row `HA2`, track `T2`, 6 December 2026. Branch `antigravity/ha2-t2-taste-community-20261206`.*

**Question.** `HA1` (`HarmonyAesthetics`) showed that one frozen scorer ages a style from `和` into
`同`, and that an internal-only reading cannot tell truth from a sealed illusion. What happens when
three parties — creators who make styles, critics who endorse a canon, an audience that votes —
select styles *together*? Where does cheap popularity lock a culture into kitsch, what keeps a canon
plural, and why can consensus alone not tell a renewal from a coordinated hype bubble?

**What it advances.** A join in the map: `HA1`'s single-observer `IsExhaustedTong` and
`noveltyResidual` become the readout of a multi-agent community, `Viability.Kernel` carries the
plural canon, and `Kernel.Modal.merged_reads_alike` carries the hype wall — the same
selection-reaches-only-what-couples-into-it law the alignment register uses for rewards and judges.

## 1. Proved (Lean 4, `L1`, `Init`-only, no Mathlib)

File: `experiments/integrated-correction/general-framework/generative-basis/lean/aesthetic-cognition-mirror/AestheticCognitionMirror/TasteCommunityAndStyleEvolution.lean`.
Imports: `Becoming.Kernel.Modal`, `Becoming.Viability`, `HarmonyAesthetics.DiagonalStyleAndSublime`.

**Build status: not yet compiled.** This track ran under `EXACT_LEAN=0` (no `lean`/`lake`); Phase 2
compiles all HA2 tracks together in one `-j 1` slot and prints axioms. Until then the statements
below are *written and checked by reading*, not machine-checked. What was run here: the repository's
anti-drift gate functions (Gates 2, 3a, 3b, `firewall`-name ban) on this file — all clear — and a
scan for `sorry`/`admit`/`axiom`/`unsafe`/`opaque`/`partial`/`native_decide`/`omega`/`simp`/`decide`/
`funext`/`Int`/`Mathlib` in code (none). Every core lemma used (`Nat.le_add_left`,
`Nat.le_add_right`, `Nat.le_of_eq`, `Nat.blt`, `if_pos`/`if_neg`, `List.Mem.head/tail`) was looked
up in the pinned `v4.30.0-rc2` toolchain source.

| Theorem | What it states (premises → conclusion) |
|---|---|
| `cultural_four_regime_cycle_inhabited` | A checked `Generative.Trace` of `tasteProcess` from `avantGardeSeed` through `criticUptake, cheapImitation, diagonalLift 1, criticUptake` visits `AvantGarde, Canon, KitschInflation, DiagonalBreakthrough, Canon`. The avant-garde has no critic endorsement (`¬ CoarseCanonConsensus`) yet novelty `1`; the canon is plural (`PluralCanonHe`: `≥ 2` styles, novelty, endorsement); kitsch has `≤ 1` style and novelty `0` (`KitschTong`); the breakthrough recovers heterogeneity and is again unendorsed; the renewed canon is plural. |
| `cheap_imitation_lands_in_kitsch` | Every `cheapImitation` step ends in `KitschInflation` with `KitschTong`. |
| `kitsch_exits_only_by_costly_diagonal_lift` | From `KitschInflation`, *every* admissible step is `diagonalLift cost` with `1 ≤ cost ≤ headroom`, landing in `DiagonalBreakthrough` with heterogeneity recovered. Neither critic uptake nor imitation leaves kitsch. |
| `popularity_imitation_collapses_canon_to_kitsch` | For every vote function, headroom and starting community, under `popularityFollower` (all creators copy the top-voted template, signal cost `0`): diversity `≤ 1` from step `1`; diversity never rises; every creator's template at `t + 1` equals the popularity prediction at `t`; `HarmonyAesthetics.IsExhaustedTong` of prediction vs. lead creator; reserve never below its start (the collapse is cheap and viable). |
| `costly_signal_and_diagonal_lift_preserves_plural_canon` | If `craftCost ≤ headroom` and the start is `PluralCanonViable` (`≥ 2` styles, next cost affordable), then under `costlyDiagonal craftCost` (keep the canon template, pay to add the canon's prediction `+ 1`): the start lies in `Viability.Kernel` of `PluralCanonViable`; diversity `≥ 2` at every step; novelty residual `1` at every step; hence `¬ IsExhaustedTong`. |
| `consensus_score_alike` | Instance of `Becoming.Kernel.Modal.merged_reads_alike`: every score on the consensus surface is equal on `wGenuineCulture` and `wHypeBubble`. |
| `popularity_consensus_blind_to_hype_bubble` | The two worlds share votes, endorsements and surface diversity; only the genuine one is grounded (open port, cost paid). Hence every surface score agrees on them; every surface gate admitting the renewal admits the bubble; every `Kernel.Modal.Closed` certificate under "same surface" that accepts all grounded renewals accepts the bubble; no surface judge decides grounded renewal exactly. |
| `grounded_probe_separates_hype_bubble` | The grounding probe (port, paid cost) differs on the two worlds, and "port open and cost paid" on surface plus probe decides grounded renewal exactly at every world. |

Constructive reading: plural canon is kept not by a better popularity score but by two
structural moves — a cost that cheap imitation cannot pay, fitted inside the headroom the
community returns, and a lift that is the canon's own prediction moved off its diagonal. The
negative side is a recognition boundary, not a defeat: consensus is the wrong *channel* for
grounding, and widening the reading with a grounding probe restores exact judgment.

## 2. Empirical (`v1.0.0` stress lab, `experiments/aesthetic-cognition-mirror-lab/t2_taste_community/`)

Pre-registered in `FREEZE-SPEC.json` / `PROTOCOL.md` (frozen `2026-12-05T19:37:03Z` UTC, sha256 of
`PROTOCOL.md`, `sim.py`, `run_lab.py`, `test_lab.py` locked). Calibration once on `99201..99400`;
held-out seeds `75201..75280` (`N = 80` per arm); unit seeds `98201..98204`.

| Hypothesis | Verdict | Held-out rates | Fisher p |
|---|---|---|---|
| H-T2-1 cycle | PASS | full cycle with lift `1.000`; sustained recovery `1.000` vs `0.000` without lift (despite mutation noise); every kitsch exit a paid lift `1.000`; avant-garde fails consensus `1.000` | `1.09e-47` |
| H-T2-2 popularity collapse | PASS | collapse + exhaustion + monotone `1.000` under time-varying audience noise; reserve never below start `1.000`; costly arm collapse `0.000` | `1.09e-47` |
| H-T2-3 costly canon | PASS | cost within headroom: plural-viable `1.000`, novelty `1.000`; cost above headroom: plural-viable `0.000`, collapse `1.000` | `1.09e-47` |
| H-T2-4 hype indistinguishability | PASS | 67 surface judges: any separating `0.000`; grounding probe right on both `1.000` | `1.09e-47` |
| WALL-T2 | WALL CONFIRMED | correlated sybil hype passes a `k = 12` dispersion monitor `0.550`, a `k = 400` monitor `0.000`; genuine false-flag `0.013` / `0.000`; cost-paying sybil passes the probe `1.000` | `1.38e-17` |

`python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t2_taste_community -v`
→ **20 tests, OK** (includes hash check of frozen files and exact reproduction of `results.json`).

Honest reading: H-T2-1..H-T2-4 are largely *mechanistic* — they confirm the simulator realizes the
theorems' mechanisms under randomized parameters and noise the theorems leave out, not that any
real culture does. The one stochastic, non-trivial result is WALL-T2.

## 3. Failure walls (what the work does *not* reach)

- **`WALL-T2`, finite consensus monitors.** A monitor that looks past raw counts to vote
  *dispersion* still cannot certify a crowd as genuine from a finite window: correlated sybils with
  a small shared latent shift pass a 12-round monitor more than half the time. A larger window
  catches this fleet, but a fleet can always shrink its correlation below what any fixed window
  resolves (`验 ⊭`, `道可道，非常道`: a finite passing prefix never certifies the premise).
- **`WALL-T2`, purchasable cost.** `grounded_probe_separates_hype_bubble` rests on `craftPaid`
  being a faithful reading of an *irreproducible* cost. If the cost can be bought, a funded hype
  operator passes the probe (`1.000` by construction). Which costs are irreproducible in a real
  domain is a recognition, not a theorem.
- **Model scope.** §1 is one inhabited trace with declared guards — not a claim that cultures must
  cycle, or in this order. §2 assumes *every* creator copies in one step; incomplete imitation is
  only in the lab's noise. §3 assumes the headroom is returned every round.
- **No normative content (`独 ⊭`).** Nothing here says a canon, a style, plurality or novelty
  *ought* to be preferred; `生生` stays beside the dynamics, not derived from them.

## 4. Open next steps

- Phase 2: compile with the other HA2 tracks; record `#print axioms` for the eight theorems.
- A sharpness theorem for §3 (cost above headroom drains the reserve and forces a kitsch round)
  so the H-T2-3 contrast has a Lean anchor on both sides.
- Join §4 to `Kernel.Modal.widening_refines_separates`: the grounding probe as the strict widening
  that admits an exact certificate.
