# Lane WD1b-numeraire: two more statements for RuinAndTime

Read `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/BUILD-COMMON.md` first and follow it. The lane folder is `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/WD1b-numeraire/`. Its overlay holds the current `Becoming/RuinAndTime.lean`, exactly as it stands on the payload branch. Edit only that file. Every existing theorem keeps its name and statement.

These two statements were proposed by another row's critic. Its full text is `/Users/ren/theories/tmp/math-logic-gaps-2026-11-30/lanes/handover/CRITIC.json`, items 1–3. Read it, then check each statement yourself before building.

**1. `kelly_numeraire`.** This is the numeraire property at a fixed horizon, in counts, by a Markov argument. It is not Breiman's almost-sure optimality, and the telling must say so.
- **Definitions.** `stakeWealth c a` for a history-dependent stake `a : List Bool → Nat`: `[] ↦ 1`, `true::w ↦ (c + a w) * …`, `false::w ↦ (c − a w) * …`. Fix the order of the history so that it matches `Typicality.courses`.
- **Lemmas.**
  - `stakeWealth_const`: `stakeWealth c (fun _ => a) = weight (c+a) (c−a)`.
  - `adaptive_total` (with the cap `∀ w, a w ≤ c`): `total (courses n) (stakeWealth c a) = (2c)^n`. That is, at even money every capped policy has the same unweighted total.
  - `kelly_wealth` (`q ≤ p`): `stakeWealth (p+q) (fun _ => p−q) = weight (2p) (2q)`.
- **Main.** `kelly_numeraire` (cap, `0 < c`): `r * mass p q n (fun w => decide (r * weight (2p) (2q) w * c^n ≤ stakeWealth c a w * (p+q)^n)) ≤ (p+q)^n`.
  - Read it as: no capped policy, however it adapts to the history, ends above `r` times the Kelly wealth on more than `1/r` of the weight.
  - Check the exact form against the critic's test before proving: `p=2, q=1, c=3, n=2`, `a [] = 1`, `a [true] = 0`, `a [false] = 2`; wealths 12, 12, 10, 2; at `r = 1` mass 4 ≤ 9, at `r = 2` empty.
  - Check the attained case: `p = q = 1, c = 1`, all-in, `r = 2^n`.
- **Corrections to carry.** `RuinAndTime.mean` is `Typicality.total_weight` at `(c+a, c−a)`, not a case of `adaptive_total`. `weight (2p) (2q) / (p+q)^n` is Kelly's wealth ratio at every `c`. Only Kelly's membership among integer stakes needs `c = p+q`.

**2. `below_every_fraction`** (gap `G p q u d < G p q c c`): `∀ r f, ∃ N, ∀ n ≥ N, r * mass p q n (fun w => decide (c^n ≤ f * weight u d w)) < (p+q)^n`.
- Read it as: a stake whose geometric step is below one, against holding, ends below every fixed fraction `1/f` of its start on a share of courses tending to one, while its mean may grow (state the mean beside it through `mean`).
- Prove it **through `bet_hedging`** at `(s*u, s*d)` against `(s*c − 1, s*c − 1)` for large `s`, with `FreeEnergyCounting.bernoulli`, so that the old law is called, not re-proved. `f = 1` is the existing second conjunct of `bet_hedging`.
- Frozen checks: `mass 1 1 6 (fun w => decide (10^6 ≤ 2 * weight 15 6 w)) = 42` and `mass 1 1 4 (…) = 11`.
- Wall: with no gap (`u = d = c`) and `f = 1` the event is every course.

**3. The horse-race reading (`kelly_race`).** This is only a sentence. `FreeEnergyCounting.bound`, with counts as outcome weights and stakes as bets, is the horse-race Kelly law at any odds; `kelly` is its two-part case through `two_parts`. Put it in the head comment and `HOME.md` as a recognition. No new theorem.

Compile with one scratch build of this overlay. Copy `../WD1-ruin-and-time/record.json` and `../WD1-ruin-and-time/HOME.md` here and extend them with the new laws and walls. Credit row MP's critic in the record's `history`. Your final answer is `REPORT.md`.
