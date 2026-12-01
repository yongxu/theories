The revised file reads sound, and I've drafted one record and one home paragraph for it; no crosswalk file was needed. I built nothing, and the revised bytes are at sha256 `8b09f863…d2f1ec`.

**The changes, read as strictly as before**
- **`left_side_needed`** is a correct wall. `u = 1` and `v = y − 1/2` are continuous, meet the right, bottom and top conditions, fail the left one, and have no common zero. It meets every premise of `poincare_miranda_square` except the one it drops.
- **`no_fixed_point_of_empty_rectangle`** is correct but trivial: when `b < a` or `d < c` the rectangle has no points. Its value is that it shows `a ≤ b` and `c ≤ d` are needed.
- **Uniform continuity at ε** is fine. `stable_sign` takes `|a − b| < ε` directly, so `both.1` and `both.2` fit as they are.
- **The header** now names Poincaré–Miranda, the wall and the rectangle form. It says "show why the left condition is needed" where "show that" would be exact; that is a trivial wording point.
- **`build.log`** shows 20 theorem declarations (13 stated) and only the three standard axioms. I'm taking it on the report's word that this log is of these bytes, since the log carries no hash.

**Record id:** `a-continuous-map-of-the-square-to-itself-fixes-some-point`. Status is "open", family F01, region `knowing`.
- The statement is 272 characters, every law is at most 414, and the validation scope is 538.
- It depends on `a-grid-map-nearly-fixes-some-point` by formal reuse, because `approximate_common_zero` calls `zero_or_sign_change_cell` and uses both of its cases.
- It lists `sperner-on-a-line` and `near-aggregation-on-a-cycle` as related.

**Files written**
- `tmp/mp-round3-2026-11-30/lanes/brouwer2/record-draft.json`
- `tmp/mp-round3-2026-11-30/lanes/brouwer2/HOME-draft.txt`

**Where the paragraph goes:** `03-KNOWING.md`, section "6. 理: lumping". It sits directly after `#r-a-grid-map-nearly-fixes-some-point` (line 371 on the worktree tip `dbfd5174a9`) and before "The merge of a part kept by the rest is [02]…'s."

**Line edit in the neighbouring paragraph:** in `#r-a-grid-map-nearly-fixes-some-point`, "Not stated: exact fixed points of continuous maps, Brouwer's theorem, …" becomes incomplete once this lands. The exact old and new text is in `HOME-draft.txt`. The Sperner paragraph stays true as written, because this proof goes by winding, not through Sperner's lemma.

**Crosswalk:** I touched no entry. No entry in `correspondences.json` or `correspondence_groups.json` names Brouwer, Poincaré–Miranda or fixed points of continuous maps, so there is no `crosswalk-edits.json`.

**What I was unsure of**
1. **The pin on `GridFixedPoint.lean`.** I referenced it at `cf10e4a4…`, the worktree's current bytes, which are identical to the scratch-build source this file compiled against. Row MP2's own draft pins `22f3f79b…`, from before its text-fix commit, so the batch should check which bytes it lands.
2. **The provenance source.** `2026-11-30-go-on-to-what-stays-unproved.md` (sha `507ba8a6…`) is committed on main but is not in the worktree.
3. **Two optional edits to other records.** `HOME-draft.txt` gives exact old and new text for each, and each would need a history note:
   - In `a-grid-map-nearly-fixes-some-point`, the scope item that says Brouwer's theorem is not stated.
   - In `sperner-on-a-line`, the "not over the reals" clause. That item is already over its 240-character cap, which only warns, and the edit makes it longer.
4. **Names.** The aliases carry the classical names "Brouwer's fixed point theorem on the square" and "Poincaré–Miranda on the square". That is appropriate because the statements are exactly those results in two dimensions, while the id avoids them.
5. **`reviewed_at_utc`** is the clock's UTC at writing time, `2026-11-30T10:28:45+00:00`.
