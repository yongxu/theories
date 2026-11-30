# Lane web: independent read 2 (confirm)
*AI-written, 30 November 2026. The same Opus reader as read 1; it did not write the Lean. It built nothing and changed no repository file.*

I read the whole of `overlay/Becoming/WebSubcritical.lean` again (731 lines). Its SHA-256 is `0df3a5a4…fc7507`, which matches the coordinator's and `FIX-1-REPORT.md`. I also read `FIX-1.md`, `FIX-1-REPORT.md`, `build.json`, `build.err` (empty), the changed parts of `REPORT.md`, and the stock `Copying.nth` (`Prelude.lean` l. 731).

## What is still wrong or newly wrong

Nothing that needs a fix. One optional wording point:

1. **`connected_total_bound` docstring** — other — **low, optional.** The docstring reads: "Assume `OneLink ups`, covering out-lists …, a complete formation list `all` without repetition, and `c + Δ*p = p+q`. Reach at time `all.length` then characterizes connection …". The first conjunct, the characterization, needs only `every`, through `kept_connected`. The docstring reads as if it needed all of the premises. The statement is not wrong, only stronger in its premises than it has to be. *Fix, if wanted:* "Given a complete list `all`, reach at time `all.length` characterizes connection (`kept_connected`); under the source premises, `Distinct all` and the gap, its summed mass …".

## Checks

**(1) Findings 1 to 10.** All ten were taken as I meant them.
- 1: Header bullets 1–3 now carry every premise: `OneLink`, the degree bounds, `Covers`, the listed starts, `Distinct all`, and the gap.
- 2: The header and the report now mark the path obstruction as an argument outside this module's proofs.
- 3: The `cylinder_eq` docstring and the report say it accurately: the instance is `mass_entry_zero` multiplied by `p+q`, joined by statement, with no call.
- 4: The `first_moment` docstring now names `survivors_first_moment`, `total_swap` and `mass_eq_total`, and says that neither theorem calls the other.
- 5: The `kept_chains_moment` docstring now states the equality and counts each listed occurrence.
- 6: The new `exists_exactly_of_sourceEvent` has no premise beyond the event. `sourceEvent_iff` and `source_bound` call it.
- 7: `connected_total_bound` now names the witness `reached ups w s₀ all.length`. It has no existential.
- 8: The docstring now says the bound has content only where `Δ*p < p+q`, that is `c > 0`, and that at `c = 0` it reads `0 ≤ …`.
- 9: `shell_mass_le` now ends in `srcs.length * (Δ * p) ^ n * (p + q) ^ N`, the same as `source_bound`. `reached_total_bound` reorders it with `Naturals.mul_right_comm`, which is correct.
- 10: `chain_vertex_at` and `chain_link_at` were added (see check 3).

**(2) The header, sentence by sentence.** It sets `D = p+q`, `r = Δ*p`, starts `s₀` and threshold one, which matches `reached`.
- Bullet 1 is `target_bound`, with in-degree `≤ Δ`, `OneLink` and any formation. It is exact.
- Bullet 2 is `shell_mass_le`, with `OneLink`, `Covers`, out-degree `≤ Δ`, starts listed and `Distinct all`. The bound is `srcs.length * r^n * D^N`, as in the Lean. It is exact.
- Bullet 3 is `reached_total_bound`, with the same premises plus `c + r = D` and every `t`. It is exact.
- The list of what is left open matches the brief, and the path claim is marked as an argument.
- The header does not tell `source_bound`, `connected_total_bound` or the walls. That leaves nothing out of what it does say, so there is nothing to fix.

**(3) New or changed statements.**
- `exists_exactly_of_sourceEvent` is true and needs no premise, because the `any` exhibits its endpoint.
- `sourceEvent_iff` keeps its earlier statement. Its forward direction is the lemma, and its backward direction uses `covers` and `starts` through `chain_exists` and `forward_mem`.
- `connected_total_bound` states `(∀ w b, reached … all.length b = true ↔ ∃ t, KeptReach … t b) ∧ c * total all (…) ≤ srcs.length * (p+q) * (p+q)^N`. It is true, through `kept_connected` with `every`, and `reached_total_bound` at `t = all.length`.
- `shell_mass_le` is true, with its premises visible, and the reordering of the last step is correct.
- `chain_vertex_at` covers `j ≤ n`, the vertex at offset `j` (`Copying.nth`, with offset `0` the head), and `exactly … (n - j)`. It is true by induction on `Shortest`. At `start`, `j = 0` gives `s₀ a` (`exactly 0`). At `step`, `j = 0` gives `hit`, and `j+1` reduces to `n - j` by `Nat.succ_sub_succ`. The truncated subtraction is harmless under `j ≤ n`.
- `chain_link_at` covers `j < n`, the vertices at `j+1` and `j`, the position at `j`, the listed link `(a, i) ∈ ups b'`, and `entry w i = true`. It is true: the zero case reads the previous chain's head by `cases prev`.
- Each of these says what its docstring says. Neither chain lemma needs `OneLink`, and neither claims to.

**(4) Frozen statements unchanged.** `OneLink` (l. 176–178), `exactly` (l. 185–187) and `target_bound` (l. 452–454) are character for character the read-1 versions.

**(5) Added docstrings.** Every declaration has one. The docstrings of `shift`, `mem_shift`, `shift_distinct`, `shift_length`, `shift_event`, `event_mass_congr`, `entry_lt`, `Web`, `reached`, `exact_of_link`, `Shortest`, `chain_exists`, `chain_end_mem`, `chain_reached`, `chain_edge`, `chain_facts`, `joined_length_le`, `backward_length`, `forward_length`, `backward_mem`, `Covers`, `forward_mem`, `different`, `different_iff`, `keptAt`, `keptAt_of_chain`, `keptAt_mass_le`, `listed_mass_le`, `covered_mass_le`, `spoke_endpoints`, `shared_wall` and `weighted_count` each match their Lean. None says more, drops a premise, or gives an unmarked reading. Two readings are worded as connections and are fine: `Web` is "lists each formation's incoming links", and `first_moment` is "general form of the swap". The only wording point is item 1 above.

**(6) Receipt.** `build.json` shows `unclean: []`, `with_axioms: {}`, 43 theorems and 57 declarations. `build.err` is empty. The imports are unchanged, and none of them is in `INSTANCES` or `APPLICATIONS`.

## Verdict

Ready. Item 1 is an optional wording point, not a required fix.

## Not read

I did not read the stock proofs behind the helpers I relied on (`kept_connected`, `kept_reach`, `distinct_keep`, `mass_split`, `Naturals.mul_right_comm` and the `ListTests` lemmas), only their statements where I needed them. I did not read the whole of `REPORT.md`'s inventory again, only its changed lines on `chain_*`, the stock paragraph and the open paragraph. I did not check `decide`'s values beyond the arithmetic I did in read 1, and I did not read lane `tree`.

## Final confirm: the placed file and its package-table row

The placed file is `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/WebSubcritical.lean` in the worktree `mp6-second-wave-20261130`. Its SHA-256 is `98926b36accb25a7172d5d25d1f526430ffc32a4566964c3b97a2f0d3bcbca62`. I compared it with `diff` against the copy of the bytes I read before (`lanes/tree/overlay/Becoming/WebSubcritical.lean`, SHA-256 `0df3a5a4…fc7507`). It differs in exactly two places, both prose. No statement, definition or proof changed, and `OneLink`, `exactly` and `target_bound` are as they were.

1. **Header line 12.** "(each position names one link up to reversal)" now reads "(each position names at most one link up to reversal)". The new wording is true of `OneLink` and is more exact than the old. The definition says that any two listed links on one position are the same link or one link and its reverse. It does not require any link to be on a position at all, so "at most one" is right.
2. **`connected_total_bound` docstring.** The new docstring is true of each conjunct. The characterization (reach at `all.length` is the same as connection by a kept chain of some finite length) uses only `every`, through `WebEnsembles.kept_connected`, and the docstring now says that completeness alone suffices. The bound uses `OneLink`, `Covers`, out-degree at most `Δ`, every start listed, `Distinct all` and `c + Δ*p = p+q`, and the docstring names all six. The bound is `srcs.length * (p+q) * (p+q)^N`, as in the Lean. This takes my optional point as I meant it.

**Package-table row for `Becoming.WebSubcritical`** (`becoming/README.md`, line 526), sentence by sentence:
- **Imports.** It names `WebEnsembles`, `SurvivingDraws`, `Flow` and `ConditionalWeights`. These are the file's imports.
- **Setting.** It says "`N` product-weighted positions with common natural weights `p:q`, `D=p+q`". That is accurate.
- **`shortest_chain`.** It says that under the link premise a first arrival at distance `n` has a kept chain through `n+1` distinct formations on `n` distinct positions. That is true. Distinct formations need no premise. Distinct positions need `OneLink`, which the sentence assumes.
- **`target_bound`.** It names the link premise and in-degree at most `Δ`, and gives the bound "times `D^n` … at most `(Δp)^n D^N`". That is exact.
- **`source_bound` and `shell_mass_le`.** It names the link premise, covering out-lists of length at most `Δ`, and `S` entries holding every start, and gives "each, multiplied by `D^n`, is at most `S (Δp)^n D^N`". That is true of both, with the assembly's rewording.
  - For `source_bound`, "the mass of some first arrival at `n`" is the source event's mass. The two are the same event by `sourceEvent_iff` under coverage and listed starts, which are among the premises named.
  - For `shell_mass_le`, the sentence names the repetition-free list it needs.
- **`reached_total_bound`.** It gives the same premises, a repetition-free list and `c+Δp=D`, and the bound `S D^(N+1)` at any time. That is equal to the Lean's `srcs.length * (p+q) * (p+q)^N` by arithmetic, so it is true.
- **`connected_total_bound`.** It says that completeness alone identifies reach at the list's length with connection, and that the summed bound holds under the source and gap premises on a complete repetition-free list. That is exact.
- **The walls.** It says "At `p=q=1` and `Δ=1`, … `4 > 2` … `14 > 8`". These match `Walls.shared_wall` (`N = 1`, from end to end) and `Walls.degree_wall` (`N = 3`, three leaves as starts, at the hub).
- **Last sentence.** It says "A sharp general threshold, giant component and infinite-size limit remain open". Nothing in the row calls the bound a threshold or a giant component.

I found nothing wrong. I did not check that the placed file builds. That is the assembly's core run, and I built nothing.

**Verdict: ready.** The placed file and its package-table row say what the Lean states.
