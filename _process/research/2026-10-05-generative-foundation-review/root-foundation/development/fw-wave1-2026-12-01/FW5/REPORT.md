FW5 goes through: the candidate holds as written, corollary included, and `Becoming.ExcessElsewhere` compiles clean (`unclean` empty, `with_axioms` `{}`) after 3 of the 60 Lean runs. The module is at `/Users/ren/theories/tmp/frontier-wave1-1201/FW5/Becoming/ExcessElsewhere.lean` (508 lines, imports only `Becoming.DrawnBeyond` and `Becoming.Admission`). The harness refused the write of `/Users/ren/theories/tmp/frontier-wave1-1201/FW5/REPORT.md` (subagents may not write report files), so it does not exist. The full report is below; it can be saved there as it stands.

# Row FW5: going past is falling short elsewhere, the cap derived in a closed whole

## 1. Theorems proved (all compile clean)

**General laws**

- **`Web.MetOn.short_of_falls`** is the stretch form of `MetOn.breaks_of_falls`.
  - Premises: each condition of `rest` is depended on at step `S` at a need it meets there; at a later step `T`, the stocks of `ds` and `rest` (with an amount `k`) are at most their stocks at `S` (with an amount `m`); and the stock of `ds` at `T` (with `k`) stands above its stock at `S`, the slack and `m`.
  - Conclusion: some condition of `rest` stands at `T` below the need it had at `S`. It is found by checking each condition in turn.
- **`Web.MetOn.breaks_of_falls_as_stretch`** proves the conclusion of the landed `breaks_of_falls` (a `Broken` dependence) from `short_of_falls` at `T = t+1`. The step law is the stretch law's case of one step.
- **`Web.not_active_of_short`**: where activity needs support (`Dependent`), and `f` at `T` still requires each condition of `rest` at a need no smaller than at `S`, a shortfall on one of them means `f` is not active at `T`.
- **`Web.MetOn.cap_with_needs`**: the cap is everything the whole held less the bearer's needs beyond. Where `f`'s needs on `rest` are met at `S`, `level S c + slack + Σ needs = stock ([c] ++ rest) S`.
- **`Flow.Balances.excess_falls_short`** is the candidate's main statement.
  - Premises: the flow balances; `Dependent`; `ds ++ rest` gains nothing at every step of `[S, S+N)`; `MetOn (fun _ => f) rest S`; at `S+N`, `f` still requires each condition of `rest` at a need no smaller.
  - Conclusion: if `stock ds S + slack < stock ds (S+N)`, then some `r ∈ rest` has `level (S+N) r < need S f r`, and `f` is not active at `S+N`.
- **`…_inflow`**: the same law without "gains nothing". The cap becomes start + slack + the stretch's inflow to `ds ++ rest`.
- **`…_past_free`**: where the whole `ds ++ rest ++ free` gains nothing over the stretch and no need is counted on `free`, the law holds past start + slack + `stock free S`. This is the stretch form of `breaks_beyond_past_free`.
- **`Flow.Balances.active_within_cap`** is the corollary. With `ds = [c]`, if `f` is active at `S+N`, then `level (S+N) c ≤ level S c + slack`.
- **`Flow.Balances.active_fitsBand`**: the band of `Web.FitsBand` becomes a consequence.
  - Premises: `f` is active at `S+N`. For each `c` that `f` then requires, a beyond `rest c` is given such that `[c] ++ rest c` gains nothing over the stretch, `f`'s needs on `rest c` are met at `S`, and they are no smaller at `S+N`.
  - Conclusion: `W.FitsBand (fun _ _ c => level S c + slack(f, rest c, S)) (level (S+N)) (S+N) f`. The need side comes from `Dependent`, the cap side from `active_within_cap`.

**Instances**, in `ExcessElsewhere.Overfull`:

- **`excess_ends_bearer`** is the case where the bearer itself ends. The bearer requires `held` (need 0) and `beyond` (need 2). A mover moves one unit from `beyond` to `held`. The derived cap is 0, so the bearer is not active after the step. `active_at_start` shows it was active before.
- **`dweller_is_a_case`**: the dweller of `DrawnBeyond` (in `Diversion`) is an instance of `excess_falls_short` at `N = 1`, with the bearer outside the family.

## 2. What did not go through

Every step of the reader's sketch compiled as written, and the needs at `S` and `S+N` aligned as the sketch had them. Three things are not reached:

- The stretch law does not count what the whole loses, because `rise_bounded_by_beyond` has no loss term. The step law does count it.
- Candidate 1b (a cap from a structural cost, `u + ρ`) was not attempted.
- That the total shortfall beyond is at least the excess is argued, not stated in Lean.

## 3. Landed laws used, and those it makes cases of

- **Used:**
  - `rise_bounded_by_beyond`, `rise_bounded_by_beyond_inflow`, `stock_not_rises_over`
  - `MetOn.stock_eq`
  - `total_append`, `total_le`, `search`, `le_of_add_le_add_right`
  - `Dependent`, `FitsBand`
  - `Diversion.*`, and `DrawnBeyond.whole_gainless`, `met_source`, `fixed_source`
- **Cases made of it:**
  - `breaks_of_falls` is the case `T = t+1`.
  - The ending in `Dweller.rise_ends_dweller` is an instance.
  - The cap of `FitsBand`, and with it `FitsBand.admits`, now follow from activity under the premises.
- `rise_bounded_by_beyond` and its inflow form, used before only inside `DrawnBeyond.lean`, are now joined to a shortfall and an ending.

## 4. Walls proved

Each wall is a balanced witness in which every other premise holds and the conclusion fails.

- **`unread_stays`** (`Dependent` dropped): the bearer is active throughout. The bearer is short of its need and still active after the step; `¬ Dependent` is proved.
- **`weakened_stays`** (fixed need dropped): the bearer's need at `beyond` drops from 2 to 1. The beyond still falls below the need at `S`, but the bearer stays active: it goes on by needing less. The shortfall needs neither the fixed need nor `Dependent`; only the ending does.
- **`spared_stays`**: the mover draws from a spare that nothing depends on. `held` rises above start + slack and the bearer stays active. This one witness carries three walls:
  - **Inflow:** `[held] ++ [beyond]` is not gainless at the step, its inflow over the stretch is exactly 1, and the inflow cap is reached exactly.
  - **Free stock:** `[held] ++ [beyond] ++ [spare]` is gainless, and `level 1 held` equals start + slack + spare. The free stock counts in full.
  - **Needs elsewhere:** what the excess draws on is not where the bearer's needs lie. Seen from the bearer's whole, that draw is inflow.
- **`at_cap_stays`** (exactness): the beyond starts at 3, so the slack is 1. `held` rises to exactly start + slack and the bearer stays active, so the derived cap cannot be lowered.

Where the bearer does not depend on what is drawn, the excess ends another formation. That is a case, not a wall (`dweller_is_a_case`).

## 5. Build

```
"unclean": [],
"audits": { "Becoming.ExcessElsewhere": { "theorems": 25, "declarations": 40, "with_axioms": {} } }
```

Three Lean runs:
1. Clean.
2. Failed: `drawing_balances` was applied to the new roomy levels.
3. Clean, the final build.

The module uses no `rw`, so no generated constants can enter. Neither import is an instances module.

## 6. Sentences the Lean shows to be wrong or overstated

- **w-measure §3, "a beyond `rest` disjoint from it":** disjointness is never used.
- **w-measure §3, "The new parts are the stretch, the self-naming, and the reading as a derived cap":**
  - The main law does not involve self-naming: `f` need not require `ds`. Naming one bearer on every condition beyond (`fun _ => f`) is exactly the landed `dwellerOn`, which is why the dweller is an instance.
  - Self-naming enters only in the cap and `FitsBand` corollary, where `f` also requires `c`.
- **"The excess at `c` (过) *is* `f`'s shortfall at `rest` (不及)":**
  - It holds of the bearer itself only where `f` requires `c`. Otherwise the shortfall belongs to whoever is named on the beyond.
  - "Is" overstates. The Lean proves an implication (an excess above the cap gives some shortfall), not an identity of amounts.
- **"Both inequalities of `FitsBand` with this cap are necessary for `f` to be active":**
  - This is true per condition, but the whole `FitsBand` needs a closed beyond for every condition `f` requires at `S+N`, including the conditions of `rest` themselves.
  - Where that beyond is empty, the cap is the condition's own level at `S`. Where no closed beyond exists, no cap is derived.
  - The cap is relative to the start `S`; it is not a fixed property of `f`.
- **"What would count against it … at fixed needs":** only the ending needs the fixed needs and `Dependent`; the shortfall does not (`weakened_stays`, `unread_stays`).
- **Row FW5, "with needs not smaller at the end":** correct, but needed only for "not active", not for the shortfall.
- **Nearest records, "neither `breaks_beyond_ends` nor `rise_bounded_by_beyond` is used outside `DrawnBeyond.lean`":** this was true on main. `rise_bounded_by_beyond` and its inflow form are now used here. `breaks_beyond_ends` is still unused here: the stretch law re-derives its rise form instead.