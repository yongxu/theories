The module is ready once one sentence in its header is fixed. Everything new is true as stated, including all five checks you asked me to do by hand. The one problem left is in the "Not proved here" paragraph, which says more than the Lean and contradicts what round 2 showed about `Ramp`. As before, I did not build anything.

## 1. The three points from last time

1. **The re-packing:** handled. `exosystem_factors_through` and `Ramp.factors_at` are gone. The model is now constructed (`listedModel`), and the factorization's source is the regulator's own law (`reached`), not step numbers.
2. **The Readings sentence:** handled. It now begins "where the blanket detects the world".
3. **The `example`:** not done; it is deferred, with the fold recorded as owed at landing. This does not block. Note that the header's "every declaration has an empty axiom report" does not cover an `example`, which is not a declaration.

## 2. The new theorems

- **`listed_orbit_returns`: true.** It is the earlier pigeonhole with the step to the world removed: `revisits_within` on the window, `le_dest`, and `held_runs_frozen` twice. The bounds are `0 < k` and `i + k ≤ L`, where `L = is.length * as.length`. `Detects` is not used, as the docstring says. `listed_world_eventually_periodic` is now an honest two-line call of it plus `world_returns`.

- **`orbit_below`: true.**
  - **Base case:** `j ≤ 0 < k ≤ i + k`.
  - **Step, when `j ≥ i + k`:** write `j = i + k + t`. From `1 ≤ k`, `(i + t) + 1 ≤ (i + t) + k = j ≤ n + 1`, so `i + t ≤ n` and the induction applies at `i + t`.
  - **The return:** `orbit (i + t) = orbit_{orbit i} t = orbit_{orbit (i + k)} t = orbit (i + k + t) = orbit j`, by `orbit_add` and `back`. Sound.
  - **Low:** the outer `∀ n` is only there to carry the induction. The useful form is `∀ j, ∃ j' < i + k, orbit j' = orbit j`, and that is the only way the module calls it (with `n := j`).

- **`searchStep`, `search`, `searchStep_found`, `searchStep_keeps`, `search_finds`: true.**
  - The search returns the last match among `0 .. n`, which is enough here.
  - `search_finds` is an induction on `n` that splits on `le_succ_cases`. Correct.
  - Low: the two `searchStep_*` lemmas have no docstrings.

- **`decoder`, `decoder_reads`: true.**
  - `reach j` gives some `j' ≤ L` with `f j' = f j`.
  - The search then finds some `s` with `f s.1 = f j`.
  - `lumped` turns `w s.1` into `w j`.
  - The default `w 0` is never reached under these premises.

- **`listed_model_decodes`: true for every `k`.**
  - Passing from the window to every step is sound. `orbit_below` places every iterate at some step `j' < i + k ≤ L`, so the window search sees every value of the orbit.
  - Listing is used only through `listed_orbit_returns`, so only on the window.
  - `Detects` is used in exactly one place: the `lumped` premise, through `world_of_frozen b detects held held`. Equal frozen iterates must give equal world parts, or the decoder could return the wrong step's world.
  - Holding is used in `listed_orbit_returns` and in `world_of_frozen`.
  - The docstring is exact, including "no choice". The only extra structure is the `DecidableEq I` and `DecidableEq A` instances, which appear in the signature.

- **`reached`: a genuine process.** Its step from `s` to `t` holds when `s` is on the frozen orbit and `t = frozen b o s`. That is the frozen step restricted to the orbit, on regulator states.

- **`listed_model_factors`: true, and the regulator's own law factoring.**
  - This time it is not a statement about step numbers.
  - The proof:
    1. it rewrites `model u` to `model (frozen s)`;
    2. it substitutes `s := orbit k`;
    3. `orbit (k + 1)` is definitionally `frozen (orbit k)`;
    4. `decodes (k + 1)`, then `alone`, then `decodes k` reversed give `model (frozen r) = α (model r)` for every reached `r`.
  - So the conclusion is exactly the honest composition of `alone` with `listed_model_decodes`, and it says nothing more than that. That is fine now, because the content lives in `listed_model_decodes`, a theorem about a constructed function rather than an assumed one.
  - Low: it duplicates `exosystem_square` (relation form) in function form. Each could point to the other in its docstring.

- **`Follower`: true, and it meets every premise of `listed_model_factors`.**
  - **`course_aligned`:** the error `xorB a e` is `false` whenever `a = e`, and the active part and the world both flip, so they stay equal. Correct.
  - **`held`:** follows from `course_aligned`.
  - **`detects`:** `detects_of_apart`, through `xorB_apart`, which is correct in all four cases.
  - **`listed`:** `L = 1 · 2 = 2`, and the parts lie in `[()]` and `[false, true]`.
  - **`alone`:** `!e`, by `rfl`.
  - **`model_at` is computed from the definition, by `rfl`, not from the theorem.** I checked it by hand:
    - the orbit from `((), true)` runs `((), true)`, `((), false)`, `((), true)`;
    - the search over `0..2` finds step 2 for `((), true)`, which reads world `ext 3 = true`;
    - it finds step 1 for `((), false)`, which reads `ext 2 = false`.
  - These values agree with `listed_model_decodes`, so the test is independent.
  - Low: like `Ramp`, `Follower` is open-loop. Its `nextActive` ignores what it senses, and it holds only because its start is aligned. Either the name or the docstring could say so, so that "Follower" is not read as feedback.

- **The header: the choice sentence is still not exact (medium, docstring-overclaims).**
  - Lines 71–74 say that for "an unlisted regulator, such as `Ramp`'s, a function needs a choice or a decision of which step reaches a state".
  - Nothing in the Lean shows that any regulator needs a choice.
  - For `Ramp` it is false: round 2 built a decoder for it without choice (`Prod.fst`, in `Ramp.factors_at`), and its reachability is plainly decidable.
  - What the Lean does show is narrower: under listing on the window and decided equality, `listedModel` is a function needing no choice. Outside that, the module constructs none in general.
  - **Suggested text:** "for an unlisted regulator the module constructs no function in general: a search needs a bound on the step at which each state is first reached, which listing supplies; for particular laws one may be given by hand (`Ramp`'s internal part)."
  - Lines 41–47 of the header are exact.

## 3. Telling, updated

On a blanketed law, the internal and active parts never read the world. So where the sensed value stays at `o` from step 1, the regulator runs from step 1 on as the orbit of one map that reads nothing of the world. From step 0 this can fail. Two such regulators that agree at step 1 agree forever, whatever their worlds. A difference between two worlds reaches a regulator no earlier than one step after a sensed value leaves `o`, and a witness shows it can arrive exactly then. Where the blanket also detects the world, the world's part at each held step is fixed by the frozen regulator's state. If the regulator's parts also lie in finite lists `is` and `as` for the first `is.length · as.length + 1` held steps, the world is eventually periodic. With decided equality, the regulator's state is then a computed function of the world's part, with no choice. Where the world steps by itself, that function carries the regulator's own step onto the world's step on every state the regulator reaches. Without holding, a two-valued memoryless regulator can track a world that never returns, so holding is the premise that forces the model.

## 4. Verdict

Not ready yet. The only block is the "such as `Ramp`'s … needs a choice" sentence in "Not proved here", which states more than the Lean and is contradicted by the round-2 decoder for `Ramp`. With that sentence corrected, the module is ready. The other notes (the `orbit_below` form, missing docstrings on the `searchStep_*` lemmas, the open-loop `Follower`, and the deferred `example`) are low and do not block.
