## Stock checked

I read the cited Lean proof bodies. COVERAGE §1 missed the closest result: `Typicality.weight_mul` already multiplies course factors step by step.

| COVERAGE case | Verdict and proof |
|---|---|
| `a-weighting-faster-than-renewal-ends-the-base` | *Confirmed.* Strict discount dominance and feasible drawdown force immediate exhaustion. An accessible faster-renewing level prevents it when zero is absorbing and holding is feasible. `Optimum.lean:7276,7290`. |
| `horizon-optima-hold-the-greatest-renewal` | *Confirmed.* A draw optimum holds maximal renewal before emptying at the horizon. `Optimum.lean:3831`. |
| `valuing-what-is-left-at-the-horizon` | *Confirmed.* Giving terminal stock equal value preserves maximal intermediate renewal and leaves the endpoint free. `Optimum.lean:3929`. |
| `keeping-forgoes-the-renewal-at-the-need` | *Confirmed.* A feasible keeping optimum leaves the need and attains maximal admissible intermediate renewal. `Optimum.lean:4440`. |
| `re-optimizing-above-a-renewal-ends-it` | *Confirmed.* Under the stated renewal and capacity premises, `course_lost_iff` gives loss exactly when draw exceeds renewal. `Optimum.lean:2722`. |
| `optima-rebuild-a-depleted-base` | *Confirmed.* Strict weighted gains force fastest feasible rebuilding while below target. `Optimum.lean:7566`. |
| `exit-from-a-margin` | *Narrower than said.* `fallsWithin_share` bounds finite-horizon additive first passage by `npq/m²`. Eventual ruin is a separate question. `ConditionalWeights.lean:890`. |
| `typicality-by-counting` | *Confirmed.* `typical` bounds frequency deviations. `weight_pow`, `weight_mul`, and `total_weight` give the course product, pointwise multiplication, and total mass. `Typicality.lean:562,576,586,206`. `TypicalRuns.lean:235` transfers the bound to run prefixes. |
| `free-energy-bound-in-counts` | *Confirmed.* `mean_two` gives weighted AM–GM. `two_parts` and its strict form already optimize a two-part allocation. `FreeEnergyCounting.lean:268,328,347`. |
| `copying-b-fold` | *Not a case.* `copying_iff` gives `k*b^n` for one fixed multiplier conditional on stock covering copying. `Copying.lean:1170`. |
| `risk-minimization-on-a-shared-renewal` | *Not a case.* `expectation_not_course` combines `outrun_below` with zero prediction error relative to preference. It compares the realized level with a chooser’s prediction. `three_end` exhibits three least-risk draws exhausting renewal. Neither proof averages courses. `FreeEnergyGuarantees.lean:651,1010`. |
| `reserve-defers-ending` | *Confirmed.* Unsupported active steps consume a finite reserve. `Reserve.lean:195`. |

## Proposed core statements

All scalars are `Nat`. Start at one. Write `S=p+q`, `W(u,d,w)=Typicality.weight u d w`, `G(u,d)=u^p*d^q`, `Tₙ(f)=total (courses n) f`, and `Mₙ[P]` for event mass under `W(p,q)`. A common denominator `c>0` makes terminal wealth `W(u,d,w)/cⁿ`.

- `mean(p,q,u,d,n) : Tₙ(W(p,q)·W(u,d))=(p*u+q*d)^n`, with pointwise multiplication.
- `allIn(p,q,n) : Mₙ[W(2,0,w)>0]=p^n`. For `0<q<p` survival share is `(p/S)ⁿ` while mean wealth is `(2p/S)ⁿ`. `mean_max(p,q,c,a)(q<p)(0<c)(a≤c) : p*(c+a)+q*(c-a)≤2*p*c`, with equality iff `a=c`.
- `typical_order(p,q,u,d,v,z)(G(u,d)<G(v,z)) : ∃ C, ∀ n, n*Mₙ[W(v,z,w)≤W(u,d,w)]≤C*S^n`. Comparing against constant rational factors after clearing denominators gives both strict cuts of the typical per-step rate `G(u,d)^(1/S)/c`. Comparing against one gives vanishing above-start share when `G(u,d)<c^S`.
- `survives(c,a)(a<c)(w : List Bool) : 0<W(c+a,c-a,w)`. `kelly(p,q,c,a)(0<q)(q≤p)(0<c)(a≤c) : L≤R ∧ (L=R ↔ S*a=c*(p-q))`, where `L=S^S*G(c+a,c-a)` and `R=c^S*G(2p,2q)`. The maximizing even-money fraction is `(p−q)/S`.

## Joins and module

**By proof.** `mean` takes about four lines through `total_congr`, `weight_mul`, and `total_weight`. All-in takes about ten more using `W(1,0)` as survival indicator. Kelly takes 25–40 through `two_parts` and `two_parts_strict`. For `typical_order`, use `weight_pow`, `typical`, and `powers_outgrow` (`Resolution.lean:1446`). For positive factors choose `K` with `max(u*z,d*v)*G(u,d)^K<G(v,z)^K`. A reversed endpoint then requires `n≤K*|q*ones−p*zeros|`. Handle zero factors by omitted outcomes and zero weights by restricting to supported courses.

**By recognition.** PL’s `SurvivingDraws.lean:71` counts the same survival event via `W(2,0,w)>0 ↔ w.all id=true`. EV17’s `SelectionHorizonWorld.lean:334` proves reversal at group ending. Cite it beside the new fitness comparison, where the two types’ offspring products face the same environmental course.

Clark, additive exit, shared renewal, and `DiscreteMetastability.lean:136` supply distinct comparisons. The latter bounds barrier crossing under a live-step exponential-moment premise. No event equivalence joins these proofs. Cite SY for recurrent classes, KJ/RA for `LockedReserve` and stochastic dissipation, CE for phase transitions, and LG for `SoundFor`. [Workboard](../../../../../../../_process/BECOMING-WORKBOARD.md)

`Becoming/RuinAndTime.lean` would be a 160–230-line Rule 9 leaf modeling compounded stakes. Counts suffice throughout. Focused compilation must settle power cancellation, the transfer to `offBy`, zero-factor branches, and the empty axiom report.

## Walls and frozen test

At `p=q=1` the all-in mean is flat. At `q=0` every supported course survives. Copying one `2:1` draw twice gives survival `2/3` against the product prediction `4/9` (PL `SurvivingDraws.lean:226`). At `a=c=1` one loss ends the stake. At `(c,a)=(3,1)` repeated losses leave `(2/3)ⁿ`, defeating a uniform positive floor. Identical types defeat `typical_order` at equality.

Freeze the reversed-endpoint implication above as the falsifier. In-memory enumeration passed 95,732 positive-factor configurations through `n=12`. At `(p,q,c,a)=(2,1,5,4)` the mean factor is `19/15` and geometric block `81/125`, yet the above-start share rises from `8/27` to `48/81` between steps three and four. Keep this counterexample to monotone decay.

## Map and verdict

Add `mean-and-typical-growth-on-a-course` beside `03-KNOWING.md#r-typicality-by-counting`, with its own `r-` anchor. Link from `04-LIFE.md#blind-selection` and `05-COLLECTIVES.md#optimum-cases`. Settle only **bet-hedging** in “Life-history and genome-decay classics: senescence, Gompertz, Muller's ratchet, mutational meltdown, Dollo's law, the Baldwin effect, bet-hedging”. [Atlas source](../../../../../../../theories/becoming/results/wisdom/history/correspondence_groups.json)

**Build** the typical-course comparison and even-money specialization. The substantive gap in the proofs read is why higher mean offspring can lose on a share of courses tending to one. The stock supplies the mean identity and allocation inequality within a few rewrites. This read-only scout ran no Lean compile.

