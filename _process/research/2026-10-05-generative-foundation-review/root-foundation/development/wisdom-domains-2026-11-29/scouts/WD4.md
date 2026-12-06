## 1. What the stock proves

I read the Lean proof bodies for all seven coverage entries.

| Record | Verdict and proof |
|---|---|
| `a-need-with-a-cap` | *Confirmed.* With withheld levels and prior balance on each required condition, band membership is exactly the pair of cumulative exchange inequalities. Exceeding the cap can leave ordinary support intact. [Admission.lean:384, 416, 670](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Admission.lean) |
| `two-sided-regulation-and-late-reading` | *Confirmed.* Balanced, opposing exchanges within the gap settle by the initial gap. A rule reading ℓ steps late that keeps a positive-floor band against every disturbance bounded by d needs width at least `2(ℓ+1)d`. [Regulation.lean:333, 886](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Regulation.lean) |
| `regulation-from-one-side-and-locally` | *Confirmed.* Overshooting at every balanced step after `T` leaves every subsequent level off target. Local settling sums by a direct call to `settles` for each condition. [Regulation.lean:285, 469](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Regulation.lean) |
| `what-a-set-point-optimum-does-beyond` | *Narrower than said.* A reachable set point contains every nearing optimum. Below it the order rises. Drain to the least eligible level beyond requires `Room` or the weaker exact premise in `least_below_iff`. [SetPointOptimum.lean:315, 468, 477, 502](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SetPointOptimum.lean) |
| `the-boundary-of-enough-under-undetermined-laws` | *Narrower than said.* Possible rest needs a reachable target with a self-loop. Assured rest needs every reachable self-loop to meet the target and every run to settle. This characterizes runs without supplying a stopping decision. [Enough.lean:96, 138](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Enough.lean) |
| `own-widening-within-the-margin` | *Not a case* of excess intake harming its recipient. Given own widening, the whole widens exactly while outsiders’ floors hold. [OwnWidening.lean:146, 160](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OwnWidening.lean) |
| `what-taking-all-excludes` | *Not a case* of an intake cap. Under gated renewal, a continuing full taker excludes a second taker from taking throughout a window one step longer than the starting level. [Exclusion.lean:246](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Exclusion.lean) |

## 2. The missing join

Use a finite intake grid `0…B`, proxy `q`, and condition grade `u`, all natural counts. Write `K i := fun _ : Unit => i`. Define `Peak B m u` as `Optimum.Nearing [()] (K m)` for the relation `fun a b => a () ≤ B → b () ≤ B → u (b ()) < u (a ())`. This imposes strict single-peakedness only on feasible comparisons.

`Rise m B q` means `∀ i j, m ≤ i → i < j → j ≤ B → q i < q j`. Let `E B m q u` contain exactly the `Bool → Nat` outcomes `(false ↦ q i, true ↦ u i)` for `m ≤ i ≤ B`. Define `step B u i` to advance one iff `i < B` and `u i < u (i+1)`, otherwise stay.

```lean
variable (B m : Nat) (q u : Nat → Nat)

postpeak (P : Peak B m u) (R : Rise m B q) :
  ∀ i j, m ≤ i → i < j → j ≤ B → q i < q j ∧ u j < u i

flank_room (P : Peak B m u) (R : Rise m B q) :
  Optimum.Room [false] [true] (E B m q u)

peak_stop (P : Peak B m u) (reachable : m ≤ B) :
  ∀ t, Law.orbit (step B u) 0 t = min t m
```

Exact stopping through observation history `h` means `Exact s h m := ∀ i, i ≤ m → (s (h i) = true ↔ i = m)`. The obstruction is already a K1 corollary:

```lean
split_stop {O : Type} (h k : Nat → O) (a b : Nat)
    (earlier : a < b) (same : h a = k a) :
  ¬ ∃ s : O → Bool, Exact s h a ∧ Exact s k b
```

## 3. Joins and placement

**By proof.** Move `Admission.fitsBand_iff_within_margins_at` (namespace `Flow`) before `supported_iff_within_margin_at`. Specialize the cap to `fun t _ c => W.level t c`. Reflexivity and `withheld_at` discharge the upper inequalities, replacing the six-line floor proof. No constant natural cap covers unbounded levels. `OwnWidening.lean:171` already calls the floor theorem.

For `postpeak`, use `Nearer` and `Regulation.gap_of_le` above the peak. A lower-grade eligible point itself witnesses `flank_room`. Then `Optimum.least_of_room` gives minimum condition grade **on the right flank**. `peak_stop` uses `Nearing.rises_below` and orbit induction. Instantiate `Kernel.Modal.agree_refutes_closed_cert` for `split_stop` in about five lines. [Optimum.lean:605](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Optimum.lean) · [Modal.lean:125](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)

**By recognition.** Regulation, exclusion and `Enough` describe different mechanisms. `RegimeMargin.rests_within` already calls `BandRest.rests_on_band`. Rule 9 permits `Becoming/Measure.lean` as a finite decision-model leaf, estimated 100–140 lines including witnesses. All statements target zero-axiom `Init` core. Singleton comparisons, eligibility witnesses and the axiom report need a focused compile.

## 4. Walls and frozen test

Grades `[0,2,1]` and `[0,2,3]` with proxy `[0,1,2]` have identical proxy **and grade** histories through intake 1. One must stop there and the other continue. `peak_stop` therefore needs the prospective comparison before committing. A known peak permits the proxy threshold `q m`. A plateau `[0,1,1]` permits premature stopping for target 2. A flat proxy with grades `[2,1]` defeats `Room`. A peak beyond `B` is unreachable.

The frozen test rejects any wrong stopping time, missing room witness, or successful common decision on that split. An in-memory enumeration passed 241 peaked curves and 3,046 curve/proxy pairs through `B=4`. No files changed or Lean compilation ran.

## 5. Map and verdict

Extend the existing records at `02-MAP.md#r-a-need-with-a-cap` and `05-COLLECTIVES.md#r-what-a-set-point-optimum-does-beyond`. Cross-link `03-KNOWING.md#r-the-boundary-of-enough-under-undetermined-laws`. The Greek–Roman “Absent” entry reads exactly:

> A need with an upper bound: too much of a thing as what ends a formation. A need here is met from below. Thin neighbours only: overcompensating giving can cycle for ever (02) and end levels above a top (review/SCIENCES.md), and the optimum laws of 05 name it as not shown

Replace with “A required level can fall below need or exceed cap. `a-need-with-a-cap` gives both margins exactly under balance. Excess entails inactivity when activity requires band membership.” A constantly active formation at level 2 with need and cap 1 witnesses the missing premise. [correspondence_groups.json:2190](../../../../../../../theories/becoming/results/wisdom/history/correspondence_groups.json)

**Build the finite stopping join.** Cite PL’s off-support indistinguishability, EV17’s horizon-dependent selection, SY’s `ReturnInReadings`, KJ/RA’s reserve drain and fibre judges, CE’s harm-aware quotient, and LG’s evaluation soundness. The new result connects a measurable pre-decision comparison to the exact intake where a rising proxy begins costing condition grade.

