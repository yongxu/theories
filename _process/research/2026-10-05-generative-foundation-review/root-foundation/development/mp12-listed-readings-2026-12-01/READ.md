# Row MP12: the independent reads

One GPT Astra session that wrote none of the Lean read twice; each report as returned, links into the working folder replaced by plain text. Its findings were applied in its words.

## First read and drafts

**ready after fixes**

All three theorem statements support the finite-reading result. The fixes concern the header’s description of what the record determines and the premise for sharpness.

### Findings, most serious first

1. **[Scope] Header, lines 5 and 14–19.** “Fixes the run” is broader than `held_readings_agree`. The conclusion equates the values of two chosen functions on the respective internal–active pairs. A constant reading, for example, can agree on entirely different states. Likewise, “read nothing of the world” describes the **frozen update of those two parts** along a held course. The sensory and external parts can still interact. I propose the title **“A finite record fixes the readings of a held regulator with listed parts”** and the wording “from step one, the internal and active parts follow a map with no external argument.” The drafts use that scope. Header · Frozen update

2. **[Missing premise] Header, lines 7–9.** The account of `Identification.bounded_agree` is exact if “states” means `StatesBelow`: every suffix of the reading history agrees forever with one starting before the bound. The upper bound works for any output type. The phrases “a bound `Identification.bounded_agree_exact` attains” and “no record length suffices” need the qualification **given two distinct output values**. For every pair of positive bounds `N, N′`, the witnesses agree for `N + N′ − 2` samples and differ at index `N + N′ − 2`. For any proposed uniform length `T`, `prefix_short` gives bounds `1` and `T + 1` and disagreement at `T`. A singleton output type admits neither counterexample. I would cite both declarations in the header. Sharpness · No uniform length

### The three statements

| Theorem | What I checked |
|---|---|
| `agree_of_listed` | Two autonomous maps, two starts, and two readings into one output type. Each supplied list contains its orbit at **every** index. For lengths `m, n`, `t + 1 < m + n` and `t < m + n − 1` select exactly the same natural indices, starting at zero. Each list contains its start, so both lengths are positive. Duplicates are allowed and can loosen the bound. Neither state nor output equality needs to be decidable. The docstring and the header’s listed-orbit sentence are accurate when agreement refers to readings. Statement |
| `frozen_orbit_listed` | For a blanketed course holding `o` at every positive step, let `L = is.length * as.length`. The internal and active lists must cover course steps **`1` through `1 + L` inclusive**, a window of `L + 1` pairs. A positive-period return within that window gives every iterate a representative before the return. “Every iterate” is correct for the orbit **started at the pair at course step one**. The docstring and header would be more precise with that start explicit. Membership says nothing about orbits from other starts or whether every listed pair is visited. Statement |
| `held_readings_agree` | Each of two blanketed courses holds its own sensory value at **all** positive steps and supplies its own component lists on its own inclusive window. Their laws, part types, and held values may differ. The readings are `r : I × A → O` and `s : J × B → O`. For product lengths `p, q`, agreement at course steps **`1` through `p + q − 1`** implies agreement at every positive step. The docstring’s “from step one” is exact. Holding supplies the frozen update along each specified course. It is an ongoing premise, cannot be certified by the finite comparison, and gives no agreement at step zero or between external worlds. No detection hypothesis is needed. Statement · Definition of holding |

**Rule 4.** I found no existing declaration with the full statement of either regulator join. `agree_of_listed` is a convenience corollary. `Pace.held_statesBelow` already converts whole-orbit listing into a reading-history bound, and `Pace.held_fixed` already compares two bounded histories under held rules. Taking the rule parameter to be `Unit` recovers arbitrary autonomous maps. `Law.statesBelow_held` instead asks for a list closed under the map, a stronger premise than coverage of one orbit. I would retain `agree_of_listed` as the list-form call used by `held_readings_agree` and cite `Identification` for the bound and its sharpness. The substantive regulator step is obtaining **whole-orbit membership from finite component windows**, then transporting the comparison back to the course readings. Pace list bound · Pace comparison · Closed-list result

The trimmed module reaches the brief’s listed-orbit cutoff and two-regulator conclusion. The earlier core supplies the sharpness and no-uniform-length results. MP12 establishes sufficiency of the product-list cutoff for held regulators and leaves its optimality for that regulator class open. I compared the overlay with round one and the implementer’s report. I did not run Lean, Lake, or a build. The empty axiom reports for the three retained theorems are the coordinator’s result.

### Drafts

- Record draft. The requested ID is preserved. The title names the readings. `validation_scope` is the literal placeholder requested for this draft and will need the registry’s text-object form when the coordinator fills it.
- Chapter paragraph. Place it in **03-KNOWING**, immediately before *Finite-dimensional linear signal generators carry excited, observed eigenvalues*. This keeps the existing “next paragraph” reference from the held-regulator result to its sufficiency result accurate and puts the finite-state comparison beside the linear one. Insertion point
- README bullet, for “Others of this kind, from the axiom-free core.”

**Verification script output**

```text
JSON parsed. All 24 template fields present in order. Draft placeholders match.
3 overlay theorems, each bound by exactly one law and listed in the proof reference.
3 dependency IDs and 1 related ID resolve to existing records and pages.
Chapter anchor and declaration tags match. All 3 Markdown links resolve by ID from their intended directories.
The new page is prospective: both links to it identify drafts/record.json.
```

## Confirm read

**ready after fixes**

The revised header states `Identification`’s sharpness and no-uniform-length results correctly. The `frozen_orbit_listed` docstring now gives the correct start and inclusive window. Module

- **Header.** In “two such regulators … agree at every step from step one,” make the readings the subject throughout: “For two such regulators with pair-list lengths `p` and `q`, chosen readings of their internal and active parts that agree at steps `1` through `p + q − 1` agree at every step from one.”
- **README headline.** “Fixes everything” exceeds the conclusion. Use “Even without linearity, a long enough record can fix every later reading when the number of states is bounded.”
- **README, first proved sentence.** “Two courses whose readings … agree forever” leaves the same ambiguity. Use “Two reading sequences with at most `N` and `N′` states agree everywhere if their first `N + N′ − 1` readings agree.” The following sharpness clause is accurate.
- **README, regulator sentence.** “With their internal and active parts listed” omits the finite windows, and “the first … steps” could include step zero. Use “Suppose two regulators each hold a sensed value from step one. Let `p` and `q` be the products of their respective part-list lengths. The lists need cover the parts only at steps `1` through `1 + p` and `1` through `1 + q`, respectively. Chosen readings of the two pairs that agree at steps `1` through `p + q − 1` then agree at every step from one.”
- **README, Stops.** For “nothing here concerns inputs,” use “Holding and the lists are supplied. The comparison covers autonomous part dynamics at the specified entries. Changing inputs and robustness across entries are outside its scope.” Final bullet

**One stale reference remains**, in the superseded README bullet. Its link still contains `fixes-the-run-of`; replace that segment with `fixes-the-readings-of`. The record, chapter anchor and link, and final bullet all use the new ID. Superseded bullet
