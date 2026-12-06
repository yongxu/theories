## Stock

I read the proof bodies cited below. The five directed proof-use links among §3’s twelve records connect **three unordered pairs**: rising take/exclusion, beyond/inflow, and coupled regimes/bounded thresholds.

| Case | Finding from the proof |
|---|---|
| Rising take | *Narrower than said.* `Exhaustion.lean:92,117,140,154`. `B+1` bounds overtaking supply. Inactivity has a further stock-dependent deadline. Permanent ending requires no restart. |
| Rise draws from beyond | *Narrower than said.* `DrawnBeyond.lean:195,272`. Gain above slack plus inflow breaks a dependence. The unread dependent lies outside the selecting group. |
| Rise past inflow | *Confirmed.* `SelectionReach.lean:109` finds some participant drawing outside the rising family. |
| Lock drains readers | *Confirmed.* `PoolFromCourse.lean:660`. Loss 42 removes corrective readers. The carrier lock returns at step three. |
| Taking all excludes | *Not a case* of own reversal. `Exclusion.lean:246` assumes the full taker continues and bounds another’s taking. |
| Run turns | *Confirmed.* `RunTurns.lean:56` locates an order break given initial order and later failure. Line 194 proves exact period three in one regime. |
| Slowing down | *Narrower than said.* `SlowingDown.lean:107,179` concerns stationary linearized fluctuations with independent noise near a specified fold. |
| Basins | *Confirmed.* `Attraction.lean:455` gives one cycle per basin under a covering list. A fixed point qualifies. |
| Coupled regimes | *Confirmed.* `RegimeMargin.lean:3315,3578` gives a partner-dependent threshold and a relay alternating `(2,3),(3,2)`. |
| Thresholds beyond a band | *Confirmed.* `RegimeMargin.lean:2980` computes an ending threshold under order preservation and a bounded top orbit. |
| Tipping and hysteresis | *Confirmed.* `ContinuousPhase.lean:646,843` proves basin convergence and two-way switching after temporary parameter changes. |
| Supported renewal | *Confirmed.* `Continuation.lean:381` reaches the target after deficit-many net-giving steps. |
| Optima rebuild | *Narrower than said.* `Optimum.lean:7566` requires strict weighted gains below target. |

Two omissions matter. `TurningInTime.lean:676` finds when reserve-blind rising use first meets stock. `EvolutionaryDrawdown.lean:420` already derives selection, deficit and cohort disappearance under embodied conversion, capped replenishment and a finite cohort floor.

## Missing proofs

**Funded rise.** The two requested records do not compose directly. A take is a flow, success is a stock, and the broken dependence can belong to someone else. The proposed bridge credits the same formation’s *paid* take to visible success. Its request reads success alone.

```text
funded_turn (F : Type) (L : Flow F Bool) (W : Web F Bool)
  (f : F) (q : Nat → Nat)
s t := W.level t true       r t := W.level t false
a t := L.take t f false     b := q (s 0)
P t := ∀ j ≤ t, 0 < r j
L.Balances W → (∀ t, f ∈ L.present t) →
(∀ x y, x<y → q x<q y) → 0<b → 0<r 0 → 0<r 1 →
(∀ t, r t=0 → a t=0) →
(∀ t, P t → L.inflow [true,false] t ≤ b ∧
  a t=min (q (s t)) (r t+b) ∧ s(t+1)=s t+a t) →
∃ n, 2≤n ∧ n≤r 0+1 ∧ r n=0 ∧ a n=0 ∧ (∀ i<n, 0<r i) ∧
  a 0<a 1 ∧ ∃ k, k+1<n ∧ a k≤a(k+1) ∧ a(k+2)<a(k+1)
```

**By proof**, `more_accumulates` on credited success pushes requests above `b`. `rise_lowers_beyond_inflow` then forces reserve down. Apply `turns_where_order_breaks` to `Nat.succ` with relation `a i ≤ a j`.

**Release and renewal.** Define `U(s,r)` to receive `b=q 0`, pay `a=min(q s,r+b)`, and enter `D` when reserve empties. Each `D` step clears spent success, restores one reserve unit from a surviving source, and restarts `U` at capacity. `cycle(q:Nat→Nat,M:Nat)` assumes strictly increasing `q`, `q 0>0`, `M>0`. For its orbit `x` from `U(0,M)`, the first depletion `n` above satisfies `∀j, x((n+M)*j)=U(0,M)`. Join `funded_turn`, `Flow.restores` and `Law.orbit_mul` **by proof**. Freezing demand at `b` keeps reserve exactly `M`.

**Two rests.** `two_rest_cost(g:Nat→Nat,H:Nat)` assumes `H>0`, monotonicity on `[0,H]`, fixed endpoints, and `∀x≤H, g x=x → x=0∨x=H`. Conclude `∃θ∈[1,H], ∀x≤H, orbit g x H = if x<θ then 0 else H`. Join `BandRest.rests_on_band` and `RegimeMargin.leading_exact` **by proof**. Minimum downward/upward state pulses are `H−θ+1` and `θ`. Falling is cheaper iff `H+1<2θ`. For `θ>1`, adding one at `θ−1` saves the high outcome. At zero it fails.

## Walls and landing

Freeze `q(s)=s+1,M=5`. Paid takes are `1,2,4,2,0`: first decline precedes depletion. Matching every request with inflow prevents depletion. Absorbing `D(s,0)` prevents renewal; absorbing the refilled state prevents restart. For `H=5`, threshold steps at `2,3,4` give opposite, equal and proposed cost orders. `DrawHistory.lean:247` already demonstrates prevention under a restored draw.

Build `Becoming/Reversal.lean` as an `Init`-only count-model leaf under rule 9. Budget 50/75/45 lines respectively, plus 35 for walls. Compile the singleton-stock balance projections, clipped transfer, full-state reset and threshold decision; require empty axiom reports. No Lean compile ran. Other stock connections are **by recognition**, saving zero proof lines.

Extend [where a run turns](../../../../../../../theories/becoming/chapters/02-MAP.md#r-where-a-run-turns) and [the draws before](../../../../../../../theories/becoming/chapters/02-MAP.md#r-the-draws-before), linking `02-MAP.md#r-supported-renewal-recovery` and `05-COLLECTIVES.md#r-what-a-rise-draws-from-beyond`.

The exact economics absence remains open: “Tainter, Ibn Khaldun and any law of the decline or cycle of states; declining returns on added organization”. Existing `DrawHistory` and CE already correct “Hysteresis in the live chapters (0 hits); 2 records use the word in correspondence fields. A band in a parameter is only proposed, in cx-dpc-hysteresis, and no law runs a path through one”. [Crosswalk source](../../../../../../../theories/becoming/results/wisdom/history/correspondence_groups.json)

**Verdict: build the bounded join and conditional cycle.** Cite EV17’s `draw_crosses_gate`, KJ/RA’s `LockedReserve.unread_drains`, CE’s switching proof, LG’s soundness-through-a-reading and PL’s off-support indistinguishability. SY’s unlanded `RecurrentCore.inCore_iff_returns` and `ReturnInReadings.eventually_returning` distinguish state return from projected return. TM retains the Yizhuan/CY interpretation.

