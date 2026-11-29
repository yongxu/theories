# Lane WD3-reversal: build

Module: `Becoming.Reversal` (file `overlay/Becoming/Reversal.lean` in this lane folder: `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/WD3-reversal/`).

Read `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/BUILD-COMMON.md` first and do what it says. Your design is `scout.out` in this lane folder. The coordinator's notes on it follow.

Build `funded_turn`, `cycle` and `two_rest_cost` with the walls the design names:
- matching every request with inflow prevents depletion;
- an absorbing `D(s,0)` prevents renewal;
- an absorbing refilled state prevents restart;
- the three threshold orders at `H = 5`.

Notes:
- Prove each by proof term through the existing laws the design names (`more_accumulates`, `rise_lowers_beyond_inflow`, `RunTurns.turns_where_order_breaks`, `Flow.restores`, `Law.orbit_mul`, `BandRest.rests_on_band`, `RegimeMargin.leading_exact`). Where a call does not fit, say so in the report.
- The frozen run `q(s) = s + 1`, `M = 5` must give paid takes `1,2,4,2,0`, the first decline before depletion. Check it by `decide` or `rfl`.
- Name `TurningInTime` (when reserve-blind rising use first meets stock) and `EvolutionaryDrawdown` in the head comment as the neighbours they are, and say whether either is a case.
- SY's `RecurrentCore` and `ReturnInReadings` are unlanded; do not import them.
