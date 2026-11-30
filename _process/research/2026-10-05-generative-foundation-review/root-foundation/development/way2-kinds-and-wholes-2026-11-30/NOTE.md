# Row WAY2 overlay: kinds in what lasts, wholes by size (30 November 2026)

Overlay only: `Becoming/WhatLasts.lean`, `Becoming/Wholes.lean` (diffs `WhatLasts.diff`, `Wholes.diff`
against main's copies). No tracked file edited, nothing committed, no lake, gate or full check run.

## Runs
Load at start: 8.19 / 10.87 / 18.88 (1, 5, 15 min); 9.8 to 14 during runs. Five Lean runs through
`leanq.sh` + `scratch_build.py` (logs `run1.log` … `run5.log`). Final (run 5):
- `Becoming.WhatLasts`: unclean `[]`, 43 theorems / 50 declarations audited, `with_axioms {}`.
- `Becoming.Wholes`: unclean `[]`, 104 theorems / 136 declarations audited, `with_axioms {}`.
Importers rebuilt clean on run 3 (PatternPassing, MapInstances, KeepingWidening, WideningOnTheMap,
TransformativeViability, ScopeDynamics, and their PreludeOnly steps).
Run 2 failed to compile (`cons₂` is `cons_cons` in this Init; no `congrArg₂`); runs 3–4 showed `propext`
in `AtLeastWhole.active_iff_inactive` (and `Rafters.tolerance` through it) from `Nat.le_of_add_le_add_right`
and then `Nat.le_of_add_le_add_left`; fixed with Prelude's `Becoming.le_of_add_le_add_right`.

## Part 1, WhatLasts.lean

### 1a `list_stock_bound` (new), `singleton_stock_bound` (now a call)
```lean
theorem list_stock_bound (closed : L.FedClosed W (fun f => f ∈ members))
    (member : g ∈ members) (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (requires : ∀ k, k < n → W.requires (T + k) g c)
    (uptake : ∀ k, k < n → 0 < L.taken (T + k) c)
    (noGiving : ∀ f ∈ members, ∀ k, k < n → L.give (T + k) f c = 0) :
    W.level (T + n) c + n ≤ W.level T c
```
Premises: list closed under feeding; a member requires `c` at each of the `n` steps; `c` balances there;
total uptake of `c` positive at each; no member gives to `c` there. Calls `givenFromWithin_of_stock_lt`.
`singleton_stock_bound`'s statement is unchanged byte for byte; its proof is now `list_stock_bound` with
`(.head [])`, uptake from `total_pos_of_mem`, and `noGiving` from `ListTests.mem_singleton_iff` +
its `noReturn` at the positive take. Nothing was missing.

### 1b kind form
Generalized below, at the giver level, for any map `kind : F → K`:
```lean
theorem GivenFromWithin.other_kind_feeder {K : Type} (kind : F → K) {f : F}
    (given : GivenFromWithin L members c T n)
    (requires : ∀ k, k < n → W.requires (T + k) f c)
    (noReturn : ∀ g ∈ members, kind g = kind f → ∀ k, k < n → L.give (T + k) g c = 0) :
    ∃ g, g ∈ members ∧ kind g ≠ kind f ∧ Feeds L W g f
```
`GivenFromWithin.other_feeder` (statement unchanged) is now its call with `kind := id`.
```lean
theorem members_fed_by_other_kinds {K : Type} (kind : F → K)
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, kind g = kind f →
      ∀ k, k < length f → L.give (T + k) g (need f) = 0) :
    ∀ f ∈ members, ∃ g, g ∈ members ∧ kind g ≠ kind f ∧ Feeds L W g f
```
(plus the section's `need length closed balances consumes beyond`). Calls `members_given_from_within`,
`GivenFromWithin.other_kind_feeder`. `members_fed_by_others` (statement unchanged) is now its call with
`kind := id` (its own-stretch `noReturn` is exactly the `id` case of this premise).
Premise chosen: the weakest the proof uses, no uniform length. With `kind := need` it reads: no member
gives to the condition it consumes on the stretch of a member consuming the same condition. A uniform
length plus each member's own-stretch no-return implies it, as does no-return over a horizon at least
every length.

### 1c loop form
```lean
theorem lasting_composition_kinds_loop {K : Type} (kind : F → K)
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, kind g = kind f →
      ∀ k, k < length f → L.give (T + k) g (need f) = 0) :
    let edge := fun g f => kind g ≠ kind f ∧ Feeds L W g f
    ∀ f ∈ members, ∃ c, PathIn members edge c c ∧ PathIn members edge c f
theorem kinds_feeding_loop_has_two_kinds {K : Type} {kind : F → K} {c : F}
    (loop : PathIn members (fun g f => kind g ≠ kind f ∧ Feeds L W g f) c c) :
    ∃ g, g ∈ members ∧ kind g ≠ kind c ∧ Feeds L W g c ∧
      PathIn members (fun g f => kind g ≠ kind f ∧ Feeds L W g f) c g
```
First calls `hasPredecessors_iff_reached_from_cycle` on `members_fed_by_other_kinds`; second calls
`cycle_has_distinct_predecessor`. `distinct_feeding_loop_has_two_members` (statement unchanged) is now
`kinds_feeding_loop_has_two_kinds (kind := id) loop`. `lasting_composition_plural_loop` is left with its
own one-line proof (through `members_fed_by_others`, itself now the `id` case), so it is already the `id`
case by its call chain; it could equally be written as `lasting_composition_kinds_loop ... id ...` with a
premise conversion of four lines — not done, as it would only lengthen it.

### 1d one-need and two-needs
```lean
theorem lasting_composition_two_needs
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, need g = need f →
      ∀ k, k < length f → L.give (T + k) g (need f) = 0)
    (nonempty : members ≠ []) :
    ∃ f g, f ∈ members ∧ g ∈ members ∧ need g ≠ need f
theorem one_need_no_members {c : C} (oneNeed : ∀ f ∈ members, need f = c)
    (noGiving : ∀ f ∈ members, ∀ g ∈ members, ∀ k, k < length f → L.give (T + k) g c = 0) :
    members = []
theorem steady_pair_two_needs :
    ∃ f g, f ∈ [true, false] ∧ g ∈ [true, false] ∧ (id g : Bool) ≠ id f
```
(the first two with the section's premises). `two_needs` calls `members_fed_by_other_kinds` with
`kind := need`. `one_need_no_members` calls `list_stock_bound` (so 1a does work in the section) against
`beyond`. Deviation from the target: the "one-kind stock bound" as a separate statement would just be
`list_stock_bound` again (every member consuming `c` adds nothing to it), so the one-kind corollary is
stated where it bites: under the section's premises such a list is empty. Non-vacuity: the steady pair
(`need := id`, length 2, stock 1) meets all premises of `two_needs` together (`steady_pair_two_needs`,
proved through the theorem), and it is an instance of 1b/1c via `steady_pair_two_member_loop`'s chain
(`lasting_composition_plural_loop` → `members_fed_by_others` → `members_fed_by_other_kinds`, `kind := id`).
`one_need_no_members` is an impossibility: its premises hold only of `[]`; dropping `oneNeed` the steady
pair is nonempty. A witness that dropping `noGiving` admits a nonempty one-need list (one member
renewing its own condition) is not in this file and was not built.
Note: `two_needs` and `one_need_no_members` are nearly contrapositives (under `oneNeed`, the two no-giving
premises coincide); kept both as asked, one could be dropped under rule 4.

Caveat added in the module docstring: a "kind" is a map of formations, read in the two-condition law as
the condition a member consumes, nothing more. Existing caveats (loop is a cycle of the relation, not in
time; fed means one positive give) kept.

## Part 2, Wholes.lean
```lean
theorem AllWhole.active_of_more_parts {parts' : F → Prop} {w' : F}
    (more : ∀ p, parts p → parts' p) (whole : W.AllWhole parts w) (whole' : W.AllWhole parts' w')
    {t : Nat} (active : W.active t w') : W.active t w
theorem _root_.Becoming.Counts.le_of_sublist {α : Type} {q : α → Prop} {as bs : List α}
    (sub : as.Sublist bs) : ∀ {n m : Nat}, Counts as q n → Counts bs q m → n ≤ m
theorem _root_.Becoming.Counts.add_not {α : Type} {q : α → Prop} :
    ∀ {as : List α} {n k : Nat}, Counts as q n → Counts as (fun a => ¬ q a) k → n + k = as.length
theorem AtLeastWhole.active_of_sublist {j j' : Nat} {ps' : List F} {w' : F}
    (sub : ps.Sublist ps') (fewer : j' ≤ j)
    (whole : W.AtLeastWhole j ps w) (whole' : W.AtLeastWhole j' ps' w') {t : Nat}
    (active : W.active t w) : W.active t w'
theorem AtLeastWhole.active_iff_inactive {j k : Nat} (whole : W.AtLeastWhole j ps w) {t : Nat}
    (inactive : Counts ps (fun p => ¬ W.active t p) k) :
    W.active t w ↔ j + k ≤ ps.length
theorem Rafters.tolerance {t : Nat} (later : 0 < t) :
    Counts rafters (fun p => ¬ web.active t p) 1 ∧
      (web.active t .remains ↔ 1 + 1 ≤ rafters.length) ∧
      (web.active t .house ↔ rafters.length + 1 ≤ rafters.length)
```
- 2a: direct from the two `AllWhole` definitions.
- 2b: strengthened to also lower the threshold (`j' ≤ j`; `j' = j` is the target). Uses `List.Sublist` from
  Init. Calls `Counts.le_of_sublist` (induction on the sublist; uses `Indicates.unique`).
- 2c: stated as an iff, in the additive form `j + k ≤ ps.length` with `k` the count of inactive listed
  parts (`Counts.add_not`, ~12 lines; both counting lemmas ~25 lines together, beside their use, noted
  as able to move to `Decidedness`). The target's `k ≤ ps.length - j` is false where `j > ps.length`
  (then `k = 0` passes but the whole is never active), so not used. The inactive count exists wherever
  the grade does, since a grade decides each part.
- Non-vacuity: 2c by `Rafters.tolerance` (both sides of the iff realized: `remains` as the whole of at
  least one, via `Whole.atLeastWhole`; `house` as the whole of all three, via `AllWhole.atLeastWhole`).
  2a: `Rafters.house` with `allWhole_self (.rafter 1)` meets its premises (not stated in Lean). 2b: no
  ready witness with a proper sublist in the file; premises are met trivially with `ps' = ps`, `w' = w`.
- No existing theorem became a call of these: `AtLeastWhole.allWhole` and friends concern other relations.

## Part 3, fit check (no edit)
`Feeding.fed_beyond_level_at`: absolute-index stretch `T ≤ t < T + n`; givers supported; one formation
`g` requires `c`, is present and takes positively at each step; `W.level T c < n`; concludes a step `t` and
a giver `f` with `L.FedBy W (g,t) (f,t)` and `W.Supported t f`; no list, no closure; proof by stretch totals
(`balance_over_stretch_on`).
`WhatLasts.givenFromWithin_of_stock_lt`: relative index `T + k`, `k < n`; a closed list and a member
requiring `c`; positive total uptake; the weaker `W.level T c < W.level (T + n) c + n`; concludes a present
member giving positively (no support); proof through `withinJoint_of_stock_lt` (`Flow.excess_bounded_at`).
Neither is a call of the other: givenFromWithin's `beyond` is weaker and it has no support premise;
fed_beyond's uptake is one formation's take and it asks support. The common lemma is
`withinJoint_of_stock_lt`: `fed_beyond_level_at` could be re-proved from it in about a dozen lines
(index translation, `total_pos`, then `givers`), but it sits in WhatLasts, above Feeding, so the fold
needs either moving that lemma down or editing Feeding.lean — both outside this overlay. Left as is.

## Noticed
- Target 2c's `k ≤ ps.length - j` form is false when `j > ps.length` (above).
- Target 1d's "one-kind stock bound" alone would restate 1a (every member consuming `c` is not used).
- `kinds_feeding_loop_has_two_kinds` with `K := C`, `kind := need` is the target's analogue; with `kind
  := id` it is the old distinct-member law, so "two kinds" includes "two members".
- Existing docstrings: nothing false found. The module text "every member is reached from a loop of two
  or more distinct formations" stays true.

---

# Fix round after the independent read (30 November 2026)

Runs this round: 2 (run 6, run 7); 7 in all. Load 6.1–12.4. Final build (run 7):
`Becoming.WhatLasts` unclean `[]`, 42 theorems / 54 declarations, `with_axioms {}`;
`Becoming.Wholes` unclean `[]`, 105 theorems / 137 declarations, `with_axioms {}`.
Run 6 failed for two reasons: an unused-variable warning in `Rafters.more_parts`, and `propext` in
`Trio.flow` (and `Trio.fed_across_kinds` through it), which came from overlapping wildcard arms
`| _, _ => 0` in its matches. Fixed by listing all six arms, as the steady pair does.

## WhatLasts.lean
1. `one_need_no_members` removed, with every mention of it. `list_stock_bound` stays; its only
   user is `singleton_stock_bound`.
2. `steady_pair_two_needs` is replaced by `namespace Trio` (70 lines):
   - `inductive Member | a | b | c`, `def members : List Member := [.a, .b, .c]`.
   - `def need : Member → Bool`: `a` and `b` ↦ `true`, `c` ↦ `false`.
   - `def flow : Flow Member Bool`: each formation takes 1 of its own condition; `c` gives 2 to
     `true`; `a` gives 1 to `false`.
   - `def web : Web Member Bool`: level 1, always active, `requires _ f d := d = need f`, need 1.
   ```lean
   theorem fed_across_kinds :
       flow.Balances web ∧ flow.Acting web ∧ web.Dependent ∧
         need .a = need .b ∧ Member.a ≠ Member.b ∧
         ∀ f ∈ members, ∃ g, g ∈ members ∧ need g ≠ need f ∧ Feeds flow web g f
   ```
   Its last conjunct is a call of `members_fed_by_other_kinds` at `kind := need`, with every
   premise supplied: `T := 0`, length 2, stock 1, closure, balance, consumption, and no member
   giving to its own kind's condition.
3. Wording at the header, `kinds_feeding_loop_has_two_kinds` and `lasting_composition_kinds_loop`:
   "members of two kinds, one of another kind than the member it starts from".
4. Header: `list_stock_bound` now carries "where that condition balances". The header now says
   which theorems are direct calls of the kind law: `other_feeder`, `members_fed_by_others` and
   `distinct_feeding_loop_has_two_members`. `lasting_composition_plural_loop` reaches the kind law
   through `members_fed_by_others`.
5. The sentence "This is a reading of `members_given_from_within`: the giver that law finds gives a
   positive amount, so it lies outside any kind barred from giving; the plurality is in the
   premise." is in both the header and the docstring of `members_fed_by_other_kinds`.

New declarations: `Becoming.WhatLasts.Trio.Member` (constructors `.a`, `.b`, `.c`),
`Becoming.WhatLasts.Trio.members`, `Becoming.WhatLasts.Trio.need`, `Becoming.WhatLasts.Trio.flow`,
`Becoming.WhatLasts.Trio.web`, `Becoming.WhatLasts.Trio.fed_across_kinds`.

## Wholes.lean
6. The two counting lemmas are renamed, with their callers updated:
   - `Becoming.Web.counts_le_of_sublist`
   - `Becoming.Web.counts_add_not`

   Their docstrings say they belong in `Becoming.Decidedness` and can move down at a train that
   rebuilds it. Statements are unchanged apart from the names.
7. `Becoming.Rafters.tolerance`: its statement is unchanged; the docstring now says exactly that.
   From the second step exactly one listed rafter is inactive, and the two iffs follow. Both
   readings go through `decided`, with `Whole.atLeastWhole` and `AllWhole.atLeastWhole`. The
   header's "tolerates none" now carries "where the parts' activity is decided", together with
   the readings `AllWhole.atLeastWhole` and `Whole.atLeastWhole`.
8. `Becoming.Rafters.more_parts` added (7 lines):
   ```lean
   theorem more_parts :
       (∀ t, web.active t .house → web.active t (.rafter 1)) ∧
         web.active 1 (.rafter 1) ∧ ¬ web.active 1 .house
   ```
   The first conjunct is `Web.AllWhole.active_of_more_parts` with
   `web.allWhole_self (.rafter 1)` and `house`.

New declarations this round in Wholes: `Becoming.Web.counts_le_of_sublist`,
`Becoming.Web.counts_add_not`, `Becoming.Rafters.more_parts`. From the first round, still present:
`Becoming.Web.AllWhole.active_of_more_parts`, `Becoming.Web.AtLeastWhole.active_of_sublist`,
`Becoming.Web.AtLeastWhole.active_iff_inactive`, `Becoming.Rafters.tolerance`.
Diffs regenerated.
