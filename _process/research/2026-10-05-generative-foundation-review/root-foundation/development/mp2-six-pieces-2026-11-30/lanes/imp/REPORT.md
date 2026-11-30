# Lane imp, round 3: the internal model principle (`Becoming.InternalModel`)

All three points are done, and the module builds clean through `mpq.sh`: `unclean: []`, `with_axioms: {}`, 47 theorems. The model is now constructed by a search, with no choice and no assumed decoder.

- Module: `/Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/imp/overlay/Becoming/InternalModel.lean` (core; imports `RequisiteVariety`, `BlanketCouplings`, `Readout`, `Experiment`).
- Last build output: `/Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/imp/build.log`.
- The harness refuses report files from subagents, so `REPORT.md` is not written; this is its text.

## The coordinator's three points

1. **`exosystem_factors_through` (blocking): replaced by a constructed model.** It is removed along with `Ramp.factors_at`.
   - **What replaces it:**
     - `listedModel` is a decoder built by searching the frozen iterates `0 .. L` with decided equality.
     - `listed_model_decodes` proves it gives the world's part at step `1 + k` for every `k`, not only on the window. Eventual periodicity (`orbit_below`) is what extends it to every step.
     - `listed_model_factors` states, through `Experiment.FactorsThrough`, that the regulator's law on the states it reaches factors through the model into `α`.
   - **Why `FactorsThrough` fits:** the source process is `reached`, the frozen step restricted to the orbit, so nothing has to commute off the orbit. The `Experiment` import stays.
   - **Size:** about 82 lines of code plus 25 of docstrings, and no axiom. The header's "needs a choice" sentence now applies only to unlisted regulators.
2. **Readings sentence:** now says "where the blanket detects the world, a regulator whose sensed value stays at `o` generates…".
3. **The `example`:** kept as an `example`. The fold owed at landing is recorded in section 6 below.

## 1. What the lane proves

The base is `RequisiteVariety`'s own reading: `model_of_held` and `model_steps` as the necessity half of the internal model principle. On a blanketed law this module adds five things.

- **The frozen map.** Where the sensed value stays at `o` from step 1, for whatever reason, the regulator runs as the orbit of one map that reads nothing of the world. This holds from step 1, not from step 0.
- **Blindness.**
  - Two regulators that agree at step 1 still agree while both sense `o`.
  - Two held regulators that agree at step 1 agree forever.
  - A change in the world reaches the regulator no earlier than one step after a sensed value leaves `o`, and it can reach it exactly then.
- **Return and eventual periodicity.** Under `Detects`, the world returns with the frozen regulator. A regulator listed on a window of `L + 1` steps (`L = is.length * as.length`) holds only a world that is eventually periodic, with start and period within `L`.
- **The internal-model square.** The world read through the frozen orbit is single-valued, and the regulator's step read through it is the world's step.
- **The model as a function.** Where the regulator is listed and equality is decided, the model is a constructed function. On reached states it carries the regulator's law onto the world's law.

## 2. Theorems

There are 47 theorems, 19 definitions and one `example`.

**Unchanged from round 2:**
- **The frozen map:** `step_agentParts`, `runs_frozen_of_sensed`, `sensed_from_one`, `course_one_add`, `held_runs_frozen`, `not_frozen_from_zero`.
- **Blindness:** `agree_until_sensed_leaves`, `held_blind`, `differs_after_sensed_leaves`, `alarm_counts`, `alarm_quiet`, `first_differs_one_after`.
- **Return:** `world_of_frozen`, `world_returns`, `world_period`, `listed_world_eventually_periodic`.
- **The square:** `held_in_reading`, `frozen_reading_single`, `frozen_reading_steps`, `frozen_reading_square`, `frozen_reading_carried`, `exosystem_square`.
- **Wall:** `bool_listed`, `tracker_course`, `holding_sensed_needed`.
- **Ramp tests:** `frozen_eq`, `orbit_eq`, `runs_frozen_at`, `reads_world_at`, `carried_at`, `square_at`.

`listed_world_eventually_periodic` is now a short call of `listed_orbit_returns` and `world_returns`.

**New this round:**

| Theorem | Statement | Calls |
|---|---|---|
| `listed_orbit_returns` | Held and listed on the window: there are `i` and `k` with `0 < k`, `i + k ≤ L` and `orbit (i + k) = orbit i`; no `Detects` | `revisits_within`, `length_pairsOf`, `le_dest`, `held_runs_frozen` |
| `orbit_below` | If `orbit (i + k) = orbit i` with `0 < k`, every iterate equals one at a step below `i + k` | `Law.orbit_add`, `le_dest` |
| `searchStep_found`, `searchStep_keeps`, `search_finds` | If `f j = r` for some `j ≤ n`, the search of steps `0 .. n` finds a step | `le_succ_cases` |
| `decoder_reads` | Where `w` goes alike across what `f` merges and every value of `f` is taken within `0 .. L`, `decoder f w L (f j) = w j` | `search_finds` |
| `listed_model_decodes` | Under `Detects`, held, listed on the window, and decided equality on `I` and `A`: `listedModel … (orbit k) = external (1 + k)` for every `k` | `listed_orbit_returns`, `orbit_below`, `decoder_reads`, `world_of_frozen` |
| `listed_model_factors` | The same premises plus `alone`: `FactorsThrough (reached b o x) (listedModel …) (Law.process α)`, i.e. `model (frozen r) = α (model r)` on reached `r` | `listed_model_decodes`, `FactorsThrough` |
| `Follower.xorB_self`, `Follower.xorB_apart`, `Follower.course_aligned`, `Follower.held`, `Follower.detects`, `Follower.listed` | A listed regulator (one internal state, a flipping active part, sensing the error of active against world) meets every premise | `detects_of_apart` |
| `Follower.model_at` | The constructed model at computed values: `((), true) ↦ true` and `((), false) ↦ false` | `rfl` |
| `Follower.factors` | `listed_model_factors` holds at `Follower` with `α = not` | `listed_model_factors` |

The `example` proves `type_of% @RequisiteVariety.unreturning_needs_unlisted_agent` from `listed_world_eventually_periodic`.

## 3. Last build

- `scratch_build.py … Becoming.InternalModel` through `mpq.sh`, exit 0.
- `unclean: []`, `theorems: 47`, `declarations: 66`, `with_axioms: {}`, no warnings.
- Ten runs for this lane in all. In this round one run failed on an unopened `Generative` namespace and one was unclean on unused binders; both are fixed.
- There are no Mathlib files in this lane.

## 4. Frozen targets

1. **`frozen`:** proved (definition).
2. **The held regulator runs frozen:** proved (`held_runs_frozen`) from step 1. `not_frozen_from_zero` shows it fails from step 0.
3. **Held regulators are blind:** proved (`held_blind`), derived from target 7. It needs no `Detects` and no premise on the worlds.
4. **The world read off the frozen regulator:** proved for two courses (`world_of_frozen`), through `model_of_held`.
5. **Return:** proved (`world_returns`, `world_period`) and pushed further.
   - `listed_orbit_returns` and `listed_world_eventually_periodic` give eventual periodicity with explicit bounds.
   - The stock obstruction is the `example`.
6. **Exosystem:** proved (`frozen_reading_single`, `frozen_reading_carried`, `frozen_reading_square`, `exosystem_square`) and pushed further.
   - For a listed regulator with decided equality, the model is a constructed function (`listedModel`), correct at every step.
   - The regulator's law factors through it into the world's law on reached states, via `FactorsThrough`.
7. **Agreement until the error shows:** proved (`agree_until_sensed_leaves`). Equal sensed values suffice, and `first_differs_one_after` shows the bound is sharp at every `m`.
8. **Wall:** proved (`holding_sensed_needed`). It shows that no unbounded model is needed; the parity table is itself a small model.

**Tests:**
- `Ramp` meets targets 2 and 4, the carrying and the square, by `rfl`.
- `Follower` meets the constructed-model targets by `rfl`.
- The wall meets every premise of `unreturning_needs_unlisted_agent` except holding.

## 5. Already in the stock

- **The necessity-half reading** is `RequisiteVariety`'s own, and this module points to it.
- **`agent_through_sensory`** is target 7 re-indexed, with target 7 as a named corollary.
- **`model_of_held`** is target 4 at steps `t + 1`.
- **`model_steps` is not called.** At one course and one step its third conjunct is just the step's definition plus holding, behind a `Detects` premise that `frozen_reading_steps` does not need.
- **Reused stock pieces:**
  - `unreturning_needs_unlisted_agent`, now a case of eventual periodicity;
  - `held_needed`, close to the wall;
  - `revisits_within`, `le_succ_cases`;
  - `BlanketCouplings.agentParts`;
  - `Readout.reading_single_iff`;
  - `Invariant`;
  - `Experiment.FactorsThrough`.
- **No search-decoder in the stock:** I found none, so `search` and `decoder` are new. `Readout.decodes_iff_of_section` needs a section, which is the thing not available here.

## 6. Unproved, doubts, and what is owed

- **Not proved:**
  - the sufficiency half of the principle;
  - robustness, or the linear structurally stable statement of Francis and Wonham;
  - a model function for an unlisted regulator, such as `Ramp`'s: there it needs a choice or a decision of which step reaches a state;
  - anything off the reached orbit;
  - an exosystem factoring for a world that reads the active part (only the held square `frozen_reading_square` covers it).
- **Doubt about the wall:** the parity table encodes the world's law, so the wall shows that no unbounded model is needed, not that no model is.
- **Doubt about naming:** the readings are marked as AI readings, and nothing is named the internal model principle.
- **Owed at landing (fold):** `RequisiteVariety.unreturning_needs_unlisted_agent` should become a call of `listed_world_eventually_periodic`. That needs the new law placed below it, so it waits until `RequisiteVariety` is on main. Until then the `example` checks that the stock statement follows.
- **Left to others:** a reader's check of this round's docstrings, the core run, and the records, which are left to the train.
