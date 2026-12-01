I proved row FW1's candidate ("a ring answers itself reversed") as written. The module compiles clean in 4 of the 60 Lean runs, with `unclean` empty and `with_axioms` `{}`. Its thresholds are sharper than the reader's.

The module is `/Users/ren/theories/tmp/frontier-wave1-1201/FW1/Becoming/RingTurns.lean`. It is a new core leaf that imports only `Becoming.RunTurns` and `Becoming.LoopReturn`; no instances module and no landed module is touched. It holds 40 theorems in 56 declarations.

**REPORT.md was not written.** The harness refused the write and said subagents must return their report as text, so the full report is below and nowhere on disk.

**Coordinator's note.** RingTurns restates none of `LeftOfRenewal`'s single-step facts (`fixed_unique_of_reverses`, `straddles_of_reverses`, `swaps`, `rests_or_alternates_of_reverses`). The odd case calls `RunTurns.reversing_period_two` on the loop's composite. The premises exclude `LeftOfRenewal.ConservedPeriodThree` by construction: in `RingTurns.step` each condition reads only its predecessor, through one link of one variable. In `conserve`, the next level and the next reserve each read both the level and the reserve, so that model is not a ring.

---

## 1. Theorems proved

Write k = m + 1 for the number of conditions. Condition 0 answers condition m through link `f 0`, and condition i+1 answers condition i through `f (i+1)`. The step is `RingTurns.step m f`.

**The ring and its return (no premises)**
- **`pass`**: `j` steps after step `t`, condition `a + j` holds the level of condition `a` at `t`, carried through links `a+1, …, a+j`.
- **`ring_return`**: in the ring whose last index is `i + j`, condition `i` at step `t + (i+j+1)` equals `LoopReturn.returnMap (around f i j)` applied to its level at `t`. This is the reader's x_i(t+k) = G_i(x_i(t)). The composite G_i is the landed `returnMap`, not a new definition.
- **`sampled`**: read once a circuit from step `r`, a condition runs the orbit of its composite: x_i(r + k·n) = orbit G_i (x_i r) n.

**Signs**
- **`Link.comp`**: on the band, a link of sign `a` followed by one of sign `b` is a link of sign `flips a b`. Two reversals keep the order.
- **`segment` and `around_q`**: one composition law, used twice. Take any property of links that:
  - holds of the identity with sign false;
  - is kept by composition, with the signs adding;
  - depends only on the links' values;
  - holds of each link `c ≤ m` with its sign.

  It then holds of the whole loop's composite, with sign `odd (ringReversals rev m)`. `ringReversals` is the whole-number count of reversing links, and the module uses no `%`.
- **`around_link`**: suppose each link keeps the band up to `hi` and keeps or reverses the order there. Then the composite keeps the band, keeps the order where the count is even, and reverses it where the count is odd.
- **`within`**: the ring keeps every condition `≤ m` within the band.

**Returns** (links signed on the band, start within the band)
- **`even_returns`**: with an even count, for every `t ≥ (m+1)·hi`, every condition is had again `m+1` steps later. The proof applies `BandRest.rests_on_band` to G_i.
- **`odd_returns`**: with an odd count, for every `t ≥ (m+1)·(hi+hi)`, every condition is had again `2(m+1)` steps later. The proof applies `RunTurns.reversing_period_two` to G_i.
- **`reflecting_returns`**: suppose each link is, on the band, the identity or the reflection `hi − y`. Then from every step `t` (not only eventually), x_i(t+k) is the reflection `hi − x_i(t)` where the count is odd, and x_i(t) where it is even.
- **`reflecting_never_one_circuit`**: with an odd count and `hi` odd, at every `t`, x_i(t+k) ≠ x_i(t) and x_i(t+2k) = x_i(t). The reader's two-valued "identity or negation" ring is the case `hi = 1`.

**The bounds are attained**
- **`shift_exact m`**: a single unit carried round `m+1` identity links is had again at `m+1`. At each `0 < t ≤ m`, condition `t` holds the unit, which it did not hold at the start, so the least period is exactly `m+1`.
- **`twisted_exact m`**: the ring with `f 0 = 1 − y` and identity links elsewhere, started from all zeros, is never had again at `m+1` and is had again at `2(m+1)`. At every `0 < t < 2(m+1)` some condition is nonzero, so the least period is exactly `2(m+1)`.
- **`pair_four`**: the reader's two-condition example (s′ = a, a′ = 1 − s) from (0,1) goes (1,1), (1,0), (0,0) and back to (0,1). It is checked by `rfl`.

**One link is the old law**
- **`one_link`**: the one-condition ring is the orbit of its link.
- **`one_link_reversing`**: `odd_returns` at `m = 0` gives `RunTurns.reversing_period_two`'s statement with the same threshold `hi + hi`.
- **`one_link_keeping`**: `even_returns` at `m = 0` gives "from step `hi` on the run is still", which is `BandRest.rests_on_band`'s rest within `hi` steps.

**Helpers:** `flips`, `odd`, `flips_not`, `flips_three`, `odd_add`, `odd_add_cond`, `odd_double`, `returnMap_append`, `reversals_add`, `reversals_none`, `reversals_twist`, `returnMap_same`, `returnMap_twist`, `divide` (division with remainder, constructive), `count_late`, `reflect_twice`, `Reflects.keeps`, `Reflects.comp`, `twist_reflects`, `le_of_eq_of_le`.

## 2. What did not go through, or was not attempted

- **Not reached: the reader's conclusion 3, middle sentences.** The reader says an odd run "has period dividing k exactly where each sampled coordinate reaches a rest of G_i", and otherwise straddles. That if-and-only-if was not attempted. Its one-step tools are `LeftOfRenewal.straddles_of_reverses` and `LeftOfRenewal.fixed_unique_of_reverses`, which are in train TR-30L on branch `claude/sa-left-of-renewal-20261130`, not on main.
  - **The join for after it lands:** an odd ring's composite G_i is one order-reversing step on the band (`around_link` with sign true). So `straddles_of_reverses`, `fixed_unique_of_reverses`, `swaps` and `rests_or_alternates_of_reverses`, applied to G_i and read through `sampled`, give that clause directly for rings. It would be a short corollary in RingTurns or in a joining module, with no new single-step fact.
  - `wall_rest_of_odd_loop` already shows that the rest branch occurs.
- **Argued, not proved: `Withholding.Ring` as a case.** Its configurations are `Prop`-valued (`answers Waits`), not levels on a band. Reading `answers_circulates` as the untwisted ring (k = 3, no reversing link, identity links) is a reading only; `shift_exact 2` is the same pattern on levels.
- **The Yijing join belongs on the instances side.** `Hexagram.waxWane_twisted` (in `HexagramSequences`) and `run_six_steps`, `twelve_steps`, `first_return`, `fourth_step` (in `Hexagrams`) are the twisted ring of six on two values. That is `twisted_exact 5`, and `reflecting_never_one_circuit` with `hi = 1, m = 5`. A core module may not import them, so an instances module would map a hexagram to six levels in {0,1} and `waxWane` to `step 5 twist`, then derive `run_six_steps` from `reflecting_returns`. `fourth_step` (period four) is consistent with this: four divides 2k = 12 and does not divide k = 6.

## 3. Landed laws used, or made cases

- **Used:** `BandRest.rests_on_band` (even case, on G_i), `RunTurns.reversing_period_two` (odd case, on G_i), `LoopReturn.returnMap` (G_i is it, so `LoopReturn`'s laws such as `loop_kept` and `never_closes_of_no_less` apply to ring circuits as they stand), `Law.orbit` and `Law.orbit_add`, `le_dest`, `Naturals.sub_add_cancel`, `Naturals.add_sub_cancel`, `Naturals.ne_of_lt`, `Naturals.succ_ne_zero`.
- **Used for a wall:** `RunTurns.ThreeCycle.returns` and `RunTurns.ThreeCycle.neither`.
- **Made cases at `m = 0`, by restatement:** `RunTurns.reversing_period_two` (`one_link_reversing`, same threshold) and `BandRest.rests_on_band` (`one_link_keeping`). The ring laws are proved through these two, so they are recovered, not re-derived.

## 4. Walls proved

- **`wall_neither`**: the sign premise is needed. The one-link ring whose link is `ThreeCycle`'s step (neither keeps nor reverses the order) is, from one, had again neither one nor two steps later from any step on. Its period three divides neither k = 1 nor 2k = 2.
- **`wall_unbounded`**: the band is needed. The ring `y ↦ y + 1` keeps the order and never returns.
- **`wall_rest_of_odd_loop`**: an odd loop can come back as itself. The reflecting ring `2 − y` on the band up to 2, started at 1, holds 1 at every step. So `reflecting_never_one_circuit` needs `hi` odd.
- **Parity is needed for the even conclusion:** `twisted_exact`, an odd ring that is never had again one circuit later.
- **The predecessor-only premise** excludes `LeftOfRenewal.ConservedPeriodThree`, as stated in the coordinator's note above.

## 5. Build

```
"unclean": [],
"audits": { "Becoming.RingTurns": { "theorems": 40, "declarations": 56, "with_axioms": {} } }
```

There were no errors or warnings. I used 4 Lean runs of the cap of 60: two failed on small tactic issues and two were clean.

## 6. Sentences the Lean shows wrong or overstated

- **Board row FW1, "with the pattern returning reversed after one circuit": overstated for general links.**
  - What is proved for order-reversing links in general is that the composite reverses the order (`around_link`). A level can still come back unchanged after one circuit, at a rest of G_i (`wall_rest_of_odd_loop`).
  - "Comes back as its reverse" holds literally only for reflecting rings (`reflecting_returns`).
  - "Never comes back as itself after one circuit" holds only for reflecting rings with odd `hi` (`reflecting_never_one_circuit`).
  - The reader's conclusion 3 gives this qualification ("exactly where … a rest"); the row's one-line summary drops it.
- **The reader's thresholds `(k−1) + hi·k` and `(k−1) + 2·hi·k` are correct but not sharp.** The Lean has `k·hi` and `k·(hi+hi)`, which give exactly `hi + hi` at k = 1. The reader's step "take the latest of the k residues" is not needed, because `rests_on_band` bounds every residue's rest by `hi`.
- **"k = 1, s = 1 is `reversing_period_two`" (and s = 0 is `rests_on_band`)** is true as a specialization, but by restatement only, as said in section 3.
- **"k = 3, s = 0 is `Withholding.Ring.answers_circulates`"** holds as a reading only: Withholding's carrier is `Prop`-valued configurations, so it is not a Lean case.

Nothing in the reader's statement was found false.