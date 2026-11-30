import Becoming.WhatLasts

/-!
# Joined in time: one piece within every `r` steps is one piece in time, at `(length - 1) · r`

`Becoming.WhatLasts` reads "one piece read forward" with time collapsed: every member of a list lies
within every other's feeding closure (`Flow.WithinFeeding`), where one giving at one step counts for
ever. Its timed notions are loops (`WhatLasts.FeedsBefore`, `WhatLasts.LoopInTime`). This module reads
joining forward in time, with a window, and states how the timed reading stands to the collapsed one
and to loops in time.

Two readings, pair by pair, of a list `members` on the `N` steps from `T`. `g` *reaches `f` within
every `r` steps* (`ReachesWithin`): read off any `r` consecutive steps of the stretch alone, `f` lies
within `g`'s closure under feeding among members at those steps (`FeedsWithin`, the link of a feeding
closure read within a window, beside `Flow.FedFromAfter`, from a step on, and `Flow.FedUpTo`, up to a
step). `g` *reaches `f` in time at window `w`* (`ReachesInTime`): at every step `t` from `T + w`
through `T + N`, `f` at `t` lies within the closure under feeding before (`WhatLasts.FeedsBefore`) of
`g` at some step of the `w` before `t`; for `g ≠ f` that is a chain of givings among members at
strictly increasing steps, all within the `w` steps before `t`. A list is *one piece* in either sense
where every two members are so joined, each way (`OnePieceWithin`, `OnePieceInTime`). Both are
closures, so a member reaches itself in both senses whatever it does, as with time collapsed; on a
stretch shorter than the window both hold of every list. On the order of arguments: `FeedsWithin`,
`ReachesWithin`, `ReachesInTime` and `WhatLasts.FeedsBefore` put the giver first; `Flow.WithinFeeding`,
`Flow.WithinFeedingFrom` and `Flow.FedFromAfter` put the fed formation first.

* **Flooding, with no decided equality.** On a list of at most `m + 1` entries take `m` relations in
  turn. A mark that is kept from each round to the next, passed along each round's links between
  listed entries, and borne by `g` at the start, is borne by `f` after the `m` rounds, where in every
  round `f` lies within `g`'s closure under that round's links between listed entries (`flood`). Each
  round either marks `f` or takes one entry out of a list that covers what is not yet marked
  (`flood_round`, `without_one`); the cover stands in for the complement, so nothing is decided. The
  relations may differ from round to round, and only the pair `g`, `f` is asked to be joined in each.
* **Within every `r` steps gives in time, at `(length - 1) · r`.** In a list of at most `n + 1`
  members, a member that reaches another within every `r` steps of a stretch reaches it in time at
  window `n · r` (`ReachesWithin.inTime`), so a list one piece within every `r` steps is one piece in
  time at that window (`OnePieceWithin.inTime`): the case of `flood` where round `i` is the `i`-th of
  the `n` windows of `r` steps before `t`, and the mark is being reached from `g` by a chain in time
  that starts within those windows. No closedness, balance or uptake is asked.
* **In time gives within every window of the same length, and so, where the stretch holds a window,
  collapsed.** A chain in time is a chain of the links of any window that holds it (`links_within`,
  from `link_within`), so reaching in time at window `w` gives reaching within every `w` steps
  (`ReachesInTime.within`). The two laws squeeze: within every `w` steps ⟸ in time at `w` ⟸ within
  every `r` steps where `n · r = w`; in a list of at most two entries the sides meet
  (`two_reach_in_time_iff_within`). A uniform window on all stretches exists in either sense
  exactly when one exists in the other (`one_piece_in_time_iff_within`). Given least such windows
  `r` and `w`, respectively windowed and ordered, `r ≤ w ≤ n · r` (`least_uniform_windows`).
  The end step of a chain can be moved later (`reach_later`), which joins successive windows. What
  reaches another within a window lies within the other's feeding closure from the window's first step
  (`within_withinFeedingFrom`), which shrinks with time (`Flow.WithinFeedingFrom.earlier` of
  `Becoming.BoundedSignificance`), and so, where the stretch holds a window (`w ≤ N`), within the
  other's feeding closure with time collapsed (`ReachesWithin.collapsed`, `OnePieceInTime.collapsed`);
  on a shorter stretch no window is asked and nothing follows. A chain in time from `(g, s)` to
  `(f, t)` lies within the feeding closure from `s` on and within the one read up to `t`
  (`closure_timed`), the two timed closures the core already had.
* **What stops giving to members reaches, from then on, no other member.** A formation that from step
  `s₀` on gives to no requirement of a member reaches no other member within every `r` steps of a
  stretch one of whose windows starts at or after `s₀` (`quits_not_reaching_within`), and so reaches
  none in time, at any window `w`, on any stretch that holds a step `t` with `T + w ≤ t` and
  `s₀ + w ≤ t` (`quits_not_reaching`). The list need not be closed under feeding. Read of every
  formation, the premise is that of `Flow.not_withinFeedingFrom`.
* **Time-collapsed joining does not give joining in time, with everything the totals show the same.**
  Two formations share one condition and each takes one unit of it a step. In one flow (`steady`) both
  give one unit a step; in the other (`lapsed`) both give one at step zero, and from step one `true`
  gives two and `false` nothing (`GaveOnce`). The two flows have the same formations taking part, the
  same takes and the same totals at every step; both balance; in both every formation feeds every
  formation, every two share a need, and every formation lies within every other's feeding closure.
  `steady` is one piece in time at window one on every stretch. In `lapsed`, every stretch longer than the window has a block without reach
  from the one-time giver (`false`) to the continuing giver (`true`) and a late endpoint without
  ordered reach from that giver. The initial gift can still reach step one at width one. `lapsed` consumes and renews at every
  step, its giver feeds itself before every next step, and the formation that gave once gives
  nothing after step zero (all clauses of `gave_once_apart_in_time`). No condition respecting
  pointwise agreement on participation, individual takes, totals, shared needs and collapsed feeding
  decides whether a balanced flow on this web is one piece in time at some window on every stretch
  (`no_collapsed_condition_decides_in_time`). Earlier results of this shape:
  along feeding, `WhatLasts.exchange_once_without_loop_in_time` has two formations that feed each
  other with time collapsed (for a positive gift) and have no loop in time at any steps. By this
  and `OnePieceInTime.loops`, they fail to join in time on a stretch holding `w + w` steps. The
  lasting premises hold on a finite stretch; along affecting, `Drawing.lapses` of
  `Becoming.ConditionInTime`, on a flow in which nothing is exchanged after the first step. What
  `GaveOnce` adds is a flow that balances, consumes and renews at every step for ever, with the totals,
  shared needs and collapsed feeding relation of a pair joined in time at window one.
* **Joining gives loops in time through every member; loops through every member do not join.** In a
  list of at most `n + 1` members one piece within every `r` steps, with two distinct members, every
  member lies on a loop in time within every `(n + 1) · r` steps (`OnePieceWithin.loops`); in a list
  one piece in time at window `w`, with two distinct members, within every `w + w` steps
  (`OnePieceInTime.loops`). More generally, two distinct formations reaching each other at windows
  `u` out and `v` back give a loop through the first within `u + v` steps (`ReachesInTime.loops`).
  The loop laws of `Becoming.WhatLasts` give a loop of some member from the
  lasting premises; these give a loop through each member from joining. The converse fails: in the
  two pairs of `Becoming.WhatLasts` every member lies on a loop in time within two steps, from every
  step, and no member of one pair reaches a member of the other, within any window or in time, on any
  stretch that holds a window (`two_pairs_loops_apart_in_time`). The first late step of
  `OnePieceWithin.loops` cannot be earlier: in the rotation of `n + 1` members at `r = cap + 1` no
  loop in time ends before step `(n + 1) · (cap + 1)` (`WhatLasts.loops_not_sooner`; by the two
  statements). That the window `(n + 1) · r` is also needed at later steps is argued, not compiled.
* **Under the lasting premises: one renewer for each consumed condition, the renewers a ring.** Under
  the premises of `WhatLasts.fed_within_window` at window `w`, where on the stretch only `giver f`
  gives to the condition `f` consumes, `giver f` feeds `f` within every `w` steps
  (`sole_giver_within`); where also every member is reached from every member along `giver`, the list
  is one piece within every `w` steps (`lasting_ring_within`), and so in time at `(length - 1) · w`
  and, where the list has two distinct members, with loops through every member within `length · w`.
  A sufficient premise; that it is necessary is not claimed. The ring cannot be dropped: the two
  pairs meet the other premises with each member's partner its one renewer and are apart
  (`two_pairs_loops_apart_in_time` with `WhatLasts.two_pairs_last_apart`; by the statements).
* **Both window bounds are attained for every size from two and every positive period `p`.**
  Set `p = cap + 1`. In the finite rotation of `m + 2` places, every period joins the list while its
  gifts last (`rotation_lasting`, `rotation_ring`, `rotation_one_piece_within`). On the stretch
  from zero ending at `(m + 2) · p - 1`, at gift budget `m + 2`, window `(m + 1) · p` works and
  every smaller one fails (`rotation_window_attained`). Place one cannot reach zero sooner on any
  stretch from zero reaching that endpoint (`rotation_not_reaching_sooner`,
  `rotation_reach_not_sooner`). The perpetual rotation agrees with each finite rotation until its
  budget runs out (`rotation_fedBy_prefix`). It joins within every period on all stretches, and its
  least uniform in-time window is `(m + 1) · p` (`rotation_uniform_window_attained`).
  In the reverse direction every member of the balanced `Pulse.flow` feeds every member on the same
  step each period. It is joined in time at `p` on every stretch. For `r < p` and `p + r ≤ N`,
  a quiet window after a pulse separates every distinct pair in the windowed reading
  (`pulse_in_time_not_within_sooner`).
* **Collapsed joining that recurs.** In a list closed under feeding, where every feeding of a member
  that occurs at some step occurs within every `r` steps of the stretch, a member within another's
  feeding closure with time collapsed reaches it within every `r` steps (`ReachesWithin.of_recurs`, a
  corollary by monotonicity of closure); so a closed list of at most `n + 1` members, one piece with
  time collapsed, whose feedings so recur, is one piece in time at `n · r`
  (`one_piece_in_time_of_recurring`). The window is attained: the rotation meets every premise at
  `r = cap + 1` on the binding stretch of `rotation_window_attained`, and each lower window fails
  there (`rotation_recurring`; by the two statements). Without recurrence, `GaveOnce.lapsed` meets every
  other premise and fails the conclusion on stretches longer than the window (by the statements).
  The closed three-place ring
  of `joined_without_every_link_recurring` joins within every single step, yet its extra link from
  zero to two occurs at step zero and in no later window.
* **Who gives, in each window.** Where equality of formations is decided, in a list one piece within
  every `r` steps with two distinct members, within every `r` steps of the stretch every member gives
  to a requirement of another member and is given to by another (`OnePieceWithin.feeds_and_fed`):
  `WhatLasts.one_forward_feeds_and_fed` read in each window, with no closedness asked.
  A reading: timed joining turns on who gives when. In `GaveOnce` the
  formation that gave once (`false`) meets the collapsed necessary condition and gives nothing after
  step zero (clauses of `gave_once_apart_in_time`), so fails this one in every window after step zero.
* **The window counts the wholes.** Where equality of wholes is decided, along a grouping into a list
  of wholes that holds the whole of every formation taking part and of every member, a member that
  reaches another within every `r` steps has its whole reach the other's whole within every `r` steps
  in the wholes' own flow, under any reading of a whole's need (`ReachesWithin.wholes`, by
  `Flow.wholes_fedBy_iff`; the windowed counterpart of `Flow.wholes_withinFeeding`); where also each
  listed whole is the whole of a member, members one piece within every `r` steps make their wholes
  one piece within every `r` steps there (`OnePieceWithin.wholes`), and so one piece in time there at
  `(number of wholes - 1) · r` (`wholes_one_piece_in_time`).
* **The join to mutual dependence in time.** Where requirements do not change with the step and the
  list holds every formation, a list one piece in time at one window on every stretch of that length
  is mutually dependent in time along affecting (`OnePieceInTime.mutuallyDependentInTime`, to
  `Flow.MutuallyDependentInTime` of `Becoming.ConditionInTime`): each feeding before is an affecting
  before, and a formation goes on to the chain's first step. The window is not kept: the target asks
  only some later step.

Limits. Amounts are natural numbers, steps discrete, the list fixed across the stretch. A link is a
giving, at one step, to a condition the next member requires at that step; whether one giving makes the
next, and which units are passed on, are not asked, and carrying across steps (`Flow.FedAcross`) is not
read. The windows of `ReachesWithin` slide: every `r` consecutive steps of the stretch are asked to
join the pair. Argued (unchecked recollection): the bound resembles that for flooding a dynamic
network connected in every round. The theorem here uses directed links and a single pair,
without decided equality. No form without a window is given. The timed
counterparts of `WhatLasts.SharesFrom` and `WhatLasts.forward_iff_shares_from` are not stated: where
members give only to conditions they require, a windowed feeding is a windowed `SharesFrom` link, so
they would restate the collapsed laws in each window (argued). Near names elsewhere read along
affecting, not feeding: `Flow.ReachesBefore` of `Becoming.Feedback` and `Flow.ReachedInTime` of
`Becoming.ReadOffInTime`. No Lean axiom is used.
-/

namespace Becoming.JoinedInTime

open WhatLasts FiniteCycles

universe u

/-! ## Flooding on a finite list -/

section Finite

variable {α : Type u}

/-- **One occurrence of a listed entry taken out.** For `x` in `ys` there is a list one shorter than
`ys` that holds every entry of `ys` other than `x`. No equality is decided. -/
theorem without_one : ∀ {x : α} {ys : List α}, x ∈ ys →
    ∃ zs : List α, zs.length + 1 = ys.length ∧ ∀ z, z ∈ ys → z = x ∨ z ∈ zs
  | _, [], mem => absurd mem ListTests.not_mem_nil
  | _, y :: ys, mem => match mem_cons_cases mem with
    | .inl same => ⟨ys, rfl, fun _ inside => match mem_cons_cases inside with
        | .inl head => .inl (head.trans same.symm)
        | .inr tail => .inr tail⟩
    | .inr tail => match without_one tail with
      | ⟨zs, len, cover⟩ => ⟨y :: zs, congrArg Nat.succ len, fun z inside =>
          match mem_cons_cases inside with
          | .inl head => .inr (Eq.subst (motive := fun v => v ∈ y :: zs) head.symm (.head zs))
          | .inr rest => (cover z rest).elim .inl (fun there => .inr (.tail y there))⟩

/-- **One round of flooding.** Premises: every `P`-marked entry is `Q`-marked (`kept`); a link of `R`
between listed entries from a `P`-marked entry ends at a `Q`-marked one (`passed`); every listed entry
is in `rest` or `P`-marked (`cover`). Then for a chain of links of `R` between listed entries from a
`P`-marked `a` to `f`: either `f` is `Q`-marked, or there is a list one shorter than `rest` such that
every listed entry is in it or `Q`-marked. -/
theorem flood_round {xs rest : List α} {R : α → α → Prop} {P Q : α → Prop}
    (kept : ∀ x, P x → Q x) (passed : ∀ x y, P x → StepIn xs R x y → Q y)
    (cover : ∀ x, x ∈ xs → x ∈ rest ∨ P x) :
    ∀ {a f : α}, «及» (StepIn xs R) a f → P a →
      Q f ∨ ∃ rest' : List α, rest'.length + 1 = rest.length ∧ ∀ x, x ∈ xs → x ∈ rest' ∨ Q x
  | _, _, .one step, at_ => .inl (passed _ _ at_ step)
  | _, _, .more step onward, at_ => match cover _ step.2.1 with
    | .inr reached => flood_round kept passed cover onward reached
    | .inl waiting => match without_one waiting with
      | ⟨rest', len, cov⟩ => .inr ⟨rest', len, fun x inside => match cover x inside with
          | .inl there => (cov x there).elim
              (fun same => .inr (Eq.subst (motive := Q) same.symm (passed _ _ at_ step))) .inl
          | .inr reached => .inr (kept x reached)⟩

/-- **Flooding.** On a list `xs` of at most `m + 1` entries, take relations `R 0`, …, `R (m - 1)` in
turn and marks `P 0`, …, `P m`. Premises: a mark is kept from each round to the next (`kept`); in each
round `i < m`, a link of `R i` between listed entries from an entry marked `P i` ends at an entry marked
`P (i + 1)` (`passed`); `g` and `f` are listed; `g` is marked `P 0`; and in each round `i < m`, `f`
lies within `g`'s closure under the links of `R i` between listed entries (`joined`). Then `f` is marked
`P m`. No equality is decided: each round that does not mark `f` shortens by one a list covering the
listed entries not yet marked (`flood_round`). -/
theorem flood {xs : List α} {R : Nat → α → α → Prop} {P : Nat → α → Prop} {g f : α} {m : Nat}
    (kept : ∀ i x, P i x → P (i + 1) x)
    (passed : ∀ i x y, i < m → P i x → StepIn xs (R i) x y → P (i + 1) y)
    (inG : g ∈ xs) (inF : f ∈ xs) (size : xs.length ≤ m + 1) (start : P 0 g)
    (joined : ∀ i, i < m → «所闭» (StepIn xs (R i)) g f) : P m f := by
  have atG : ∀ i, P i g := fun i => by
    induction i with
    | zero => exact start
    | succ i ih => exact kept i g ih
  have rounds : ∀ k, k ≤ m →
      P k f ∨ ∃ rest : List α, rest.length + (k + 1) ≤ xs.length ∧ ∀ x, x ∈ xs → x ∈ rest ∨ P k x := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨rest, len, cov⟩ := without_one inG
      exact .inr ⟨rest, Nat.le_of_eq len, fun x inside => (cov x inside).elim
        (fun same => .inr (Eq.subst (motive := P 0) same.symm start)) .inl⟩
    | succ k ih =>
      intro le
      match ih (Nat.le_of_succ_le le) with
      | .inl done => exact .inl (kept k f done)
      | .inr ⟨rest, len, cover⟩ =>
        match «所闭当且仅当同一或及».mp (joined k le) with
        | .inl same => exact .inl (Eq.subst (motive := P (k + 1)) same (atG (k + 1)))
        | .inr reach =>
          match flood_round (P := P k) (Q := P (k + 1)) (kept k)
              (fun x y marked step => passed k x y le marked step) cover reach (atG k) with
          | .inl done => exact .inl done
          | .inr ⟨rest', len', cover'⟩ =>
            have shorter : rest'.length + (k + 1 + 1) = rest.length + (k + 1) :=
              (Nat.succ_add rest'.length (k + 1)).symm.trans (congrArg (· + (k + 1)) len')
            exact .inr ⟨rest', Nat.le_trans (Nat.le_of_eq shorter) len, cover'⟩
  match rounds m (Nat.le_refl m) with
  | .inl done => exact done
  | .inr ⟨rest, len, cover⟩ =>
    have short : rest.length ≤ 0 := le_of_add_le_add_right (m + 1) (by
      rw [Nat.zero_add]
      exact Nat.le_trans len size)
    have empty : rest = [] := nil_of_length_zero (Nat.le_antisymm short (Nat.zero_le _))
    match cover f inF with
    | .inl waiting =>
      exact absurd (Eq.subst (motive := fun l => f ∈ l) empty waiting) ListTests.not_mem_nil
    | .inr done => exact done

end Finite

variable {F C : Type}

/-! ## Joining read within a window, and in time -/

section Readings

variable (L : Flow F C) (W : Web F C) (members : List F)

/-- **`g` feeds `f` at one of the `r` steps from `a`**: at a step `a + j` with `j < r`, `g`, taking
part, gives to a condition `f` then requires (`Flow.FedBy`). The link of a feeding closure read within a
window, beside `Flow.FedFromAfter` (from a step on) and `Flow.FedUpTo` (up to a step). -/
def FeedsWithin (a r : Nat) (g f : F) : Prop :=
  ∃ j, j < r ∧ L.FedBy W (f, a + j) (g, a + j)

/-- **`g` reaches `f` within every `r` steps of the stretch.** For every `k` with `k + r ≤ N`, `f`
lies within `g`'s closure under feeding between members at the `r` steps from `T + k`. The windows
slide. Where `N < r` no window is asked. -/
def ReachesWithin (T N r : Nat) (g f : F) : Prop :=
  ∀ k, k + r ≤ N → «所闭» (StepIn members (FeedsWithin L W (T + k) r)) g f

/-- **`g` reaches `f` in time at window `w`.** At every step `t` from `T + w` through `T + N`, `f` at
`t` lies within the closure under feeding before (`WhatLasts.FeedsBefore`) of `g` at some step `s`
with `t ≤ s + w`. For `g ≠ f` that is a chain of givings among members at strictly increasing steps
from `s` on, the last before `t`. Where `N < w` no step is asked. -/
def ReachesInTime (T N w : Nat) (g f : F) : Prop :=
  ∀ t, T + w ≤ t → t ≤ T + N → ∃ s, t ≤ s + w ∧ «所闭» (FeedsBefore L W members) (g, s) (f, t)

/-- **One piece read forward within every `r` steps**: every member reaches every member within every
`r` steps of the stretch. -/
def OnePieceWithin (T N r : Nat) : Prop :=
  ∀ g, g ∈ members → ∀ f, f ∈ members → ReachesWithin L W members T N r g f

/-- **One piece read forward in time at window `w`**: every member reaches every member in time at
window `w` on the stretch. -/
def OnePieceInTime (T N w : Nat) : Prop :=
  ∀ g, g ∈ members → ∀ f, f ∈ members → ReachesInTime L W members T N w g f

end Readings

section Laws

variable {L : Flow F C} {W : Web F C} {members : List F}

/-- **The end step of a chain in time is only a bound**: a chain of feeding before from `a` to `b` is
one from `a` to `b.1` at any step from `b.2` on. An unfolding of `WhatLasts.FeedsBefore`, whose last
link asks only that its step come before the end's. -/
theorem reach_later : ∀ {a b : F × Nat}, «及» (FeedsBefore L W members) a b →
    ∀ {t : Nat}, b.2 ≤ t → «及» (FeedsBefore L W members) a (b.1, t)
  | _, _, .one step, _, le =>
    .one ⟨step.1, step.2.1, Nat.lt_of_lt_of_le step.2.2.1 le, step.2.2.2⟩
  | _, _, .more step rest, _, le => .more step (reach_later rest le)

/-- **Within every `r` steps gives in time, at `n · r`.** In a list of at most `n + 1` entries, where
`g` and `f` are members and `g` reaches `f` within every `r` steps of the `N` steps from `T`, `g`
reaches `f` in time at window `n · r` on that stretch. The case of `flood` where round `i` reads the
`r` steps from `t - (n - i) · r` and the mark is "is `g`, or is reached by a chain in time from `g` at
a step from `t - n · r` on, by the round's first step". Nothing is asked of closedness, balance or
uptake, and no equality is decided. -/
theorem ReachesWithin.inTime {T N r n : Nat} {g f : F}
    (inG : g ∈ members) (inF : f ∈ members) (size : members.length ≤ n + 1)
    (within : ReachesWithin L W members T N r g f) : ReachesInTime L W members T N (n * r) g f := by
  intro t late by_
  obtain ⟨d, at_⟩ := le_dest late
  subst at_
  have room : n * r + d ≤ N := Naturals.le_of_add_le_add_left (k := T) (by
    rw [← Nat.add_assoc T (n * r) d]
    exact by_)
  have grow : ∀ i, T + (d + i * r) ≤ T + (d + (i + 1) * r) := fun i =>
    Nat.add_le_add_left (Nat.add_le_add_left (by
      rw [Nat.succ_mul i r]
      exact Nat.le_add_right (i * r) r) d) T
  have marked : f = g ∨
      ∃ s, T + d ≤ s ∧ «及» (FeedsBefore L W members) (g, s) (f, T + (d + n * r)) :=
    flood (xs := members) (m := n) (g := g) (f := f)
      (R := fun i => FeedsWithin L W (T + (d + i * r)) r)
      (P := fun i x => x = g ∨
        ∃ s, T + d ≤ s ∧ «及» (FeedsBefore L W members) (g, s) (x, T + (d + i * r)))
      (fun i _ mark => match mark with
        | .inl same => .inl same
        | .inr ⟨s, early, reach⟩ => .inr ⟨s, early, reach_later reach (grow i)⟩)
      (fun i x y _ mark step => by
        obtain ⟨inX, inY, j, below, fed⟩ := step
        have before : T + (d + i * r) + j < T + (d + (i + 1) * r) := by
          rw [Nat.succ_mul i r, ← Nat.add_assoc d (i * r) r, ← Nat.add_assoc T (d + i * r) r]
          exact Nat.add_lt_add_left below _
        match mark with
        | .inl same =>
          subst same
          exact .inr ⟨T + (d + i * r) + j,
            Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right d (i * r)) T) (Nat.le_add_right _ j),
            .one ⟨inX, inY, before, fed⟩⟩
        | .inr ⟨s, early, reach⟩ =>
          exact .inr ⟨s, early,
            «及之传递» (reach_later reach (Nat.le_add_right _ j)) (.one ⟨inX, inY, before, fed⟩)⟩)
      inG inF size (.inl rfl)
      (fun i below => within (d + i * r) (Nat.le_trans (by
        rw [Nat.add_assoc d (i * r) r, ← Nat.succ_mul i r, Nat.add_comm d]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right r below) d) room))
  have fin : T + (d + n * r) = T + n * r + d :=
    (congrArg (T + ·) (Nat.add_comm d (n * r))).trans (Nat.add_assoc T (n * r) d).symm
  match marked with
  | .inl same =>
    subst same
    exact ⟨T + n * r + d, Nat.le_add_right _ _, «所闭之自反» _ _⟩
  | .inr ⟨s, early, reach⟩ =>
    rw [fin] at reach
    exact ⟨s, by
      rw [Nat.add_right_comm T (n * r) d]
      exact Nat.add_le_add_right early (n * r), «及之所闭» _ _ reach⟩

/-- **One piece within every `r` steps is one piece in time at `(length - 1) · r`.** A list of at most
`n + 1` entries that is one piece within every `r` steps of a stretch is one piece in time at window
`n · r` on it: `ReachesWithin.inTime` at every two members. The window is attained
(`rotation_window_attained`). -/
theorem OnePieceWithin.inTime {T N r n : Nat} (size : members.length ≤ n + 1)
    (one : OnePieceWithin L W members T N r) : OnePieceInTime L W members T N (n * r) :=
  fun g inG f inF => ReachesWithin.inTime inG inF size (one g inG f inF)

/-- **A link of feeding before is a link of any window that holds its step**: where `a` feeds `b`
before and `a`'s step is one of the `r` steps from `lo`, `a.1` feeds `b.1`, both members, within those
steps. An unfolding. -/
theorem link_within {a b : F × Nat} (step : FeedsBefore L W members a b) {lo r : Nat}
    (low : lo ≤ a.2) (high : a.2 < lo + r) : StepIn members (FeedsWithin L W lo r) a.1 b.1 :=
  match a, step, low, high with
  | (x, u), step, low, high => match le_dest low with
    | ⟨j, at_⟩ => by
      have at' : u = lo + j := at_
      subst at'
      exact ⟨step.1, step.2.1, j, Naturals.lt_of_add_lt_add_left high, step.2.2.2⟩

/-- **A chain in time is a chain of the links of any window that holds it.** A chain of feeding before
from `a` to `b`, with `lo ≤ a.2` and `b.2 ≤ lo + r`, is a chain from `a.1` to `b.1` of feedings between
members at the `r` steps from `lo`: every link's step is at or after `a.2` and before `b.2`
(`WhatLasts.feedsBefore_reach`). It sharpens the collapsed path of `feedsBefore_reach` to the window: a
windowed link is a link of `WhatLasts.Feeds`. -/
theorem links_within : ∀ {a b : F × Nat}, «及» (FeedsBefore L W members) a b →
    ∀ {lo r : Nat}, lo ≤ a.2 → b.2 ≤ lo + r → «及» (StepIn members (FeedsWithin L W lo r)) a.1 b.1
  | _, _, .one step, _, _, low, high =>
    .one (link_within step low (Nat.lt_of_lt_of_le step.2.2.1 high))
  | _, _, .more step rest, _, _, low, high =>
    .more (link_within step low
        (Nat.lt_of_lt_of_le (Nat.lt_trans step.2.2.1 (feedsBefore_reach rest).1) high))
      (links_within rest (Nat.le_trans low (Nat.le_of_lt step.2.2.1)) high)

/-- **In time at window `w` gives within every `w` steps.** Where `g` reaches `f` in time at window
`w` on the `N` steps from `T`, `g` reaches `f` within every `w` steps of them: the chain in time found
at the step that ends the window lies in the window (`links_within`). With `ReachesWithin.inTime` it is
the necessary side of the squeeze; in a list of at most two entries the sides meet
(`two_reach_in_time_iff_within`). -/
theorem ReachesInTime.within {T N w : Nat} {g f : F}
    (inTime : ReachesInTime L W members T N w g f) : ReachesWithin L W members T N w g f :=
  fun k room =>
    match inTime (T + k + w) (Nat.add_le_add_right (Nat.le_add_right T k) w) (by
        rw [Nat.add_assoc T k w]
        exact Nat.add_le_add_left room T) with
    | ⟨_, near, closure⟩ =>
      match «所闭当且仅当同一或及».mp closure with
      | .inl same => Eq.subst (motive := fun z => «所闭» (StepIn members (FeedsWithin L W (T + k) w)) g z)
          (congrArg Prod.fst same) («所闭之自反» _ g)
      | .inr reach =>
        «及之所闭» _ _ (links_within reach (le_of_add_le_add_right w near) (Nat.le_refl _))

/-- A uniform window on all stretches exists for one reading exactly when it exists for
the other. The two witnesses may differ, as quantified by the two implications of the squeeze. -/
theorem one_piece_in_time_iff_within :
    (∃ w, ∀ T N, OnePieceInTime L W members T N w) ↔
      ∃ r, ∀ T N, OnePieceWithin L W members T N r :=
  ⟨fun ⟨w, one⟩ => ⟨w, fun T N g inG f inF => (one T N g inG f inF).within⟩,
   fun ⟨r, one⟩ => ⟨(members.length - 1) * r, fun T N =>
     (one T N).inTime (by cases members with
       | nil => exact Nat.zero_le _
       | cons _ _ => exact Nat.le_refl _)⟩⟩

/-- For least uniform windows, the two implications bound the least ordered window
between the least windowed one and `n` times it. The minima are supplied as premises. -/
theorem least_uniform_windows {n r w : Nat} (size : members.length ≤ n + 1)
    (within : ∀ T N, OnePieceWithin L W members T N r)
    (timed : ∀ T N, OnePieceInTime L W members T N w)
    (leastR : ∀ k, (∀ T N, OnePieceWithin L W members T N k) → r ≤ k)
    (leastW : ∀ k, (∀ T N, OnePieceInTime L W members T N k) → w ≤ k) :
    r ≤ w ∧ w ≤ n * r :=
  ⟨leastR w (fun T N g inG f inF => (timed T N g inG f inF).within),
   leastW (n * r) (fun T N => (within T N).inTime size)⟩

/-- **In a list of at most two entries, in time at window `r` is exactly within every `r` steps.** For
members `g`, `f` of a list of at most two entries, `g` reaches `f` in time at window `r` on a stretch
exactly where `g` reaches `f` within every `r` steps of it: `ReachesInTime.within` one way,
`ReachesWithin.inTime` at `n = 1` the other. -/
theorem two_reach_in_time_iff_within {T N r : Nat} {g f : F} (inG : g ∈ members)
    (inF : f ∈ members) (size : members.length ≤ 2) :
    ReachesInTime L W members T N r g f ↔ ReachesWithin L W members T N r g f :=
  ⟨ReachesInTime.within, fun within =>
    Eq.subst (motive := fun w => ReachesInTime L W members T N w g f)
      ((Nat.succ_mul 0 r).trans ((congrArg (· + r) (Nat.zero_mul r)).trans (Nat.zero_add r)))
      (ReachesWithin.inTime (n := 1) inG inF size within)⟩

/-- A feeding at one of the `r` steps from `a` is a feeding from step `a` on (`Flow.FedFromAfter`). -/
theorem FeedsWithin.fedFromAfter {a r : Nat} {g f : F} (feeds : FeedsWithin L W a r g f) :
    L.FedFromAfter W a f g :=
  match feeds with
  | ⟨j, _, fed⟩ => ⟨a + j, Nat.le_add_right a j, fed⟩

/-- **What reaches another within a window lies within the other's feeding closure from the window's
first step.** Where `f` lies within `g`'s closure under feeding between members at the `r` steps from
`a`, `g` lies within `f`'s feeding closure from `a` on (`Flow.WithinFeedingFrom`, which puts the fed
formation first): each windowed link is a feeding from `a` on, read the other way round
(`«所闭之逆»`). -/
theorem within_withinFeedingFrom {a r : Nat} {g f : F}
    (within : «所闭» (StepIn members (FeedsWithin L W a r)) g f) : L.WithinFeedingFrom W a f g :=
  «所闭之逆».mp («所闭之单调» (S := «逆» (L.FedFromAfter W a))
    (fun _ _ step => FeedsWithin.fedFromAfter step.2.2) g f within)

/-- **A chain in time lies within both timed feeding closures of the core.** Where `f` at `t` lies
within the closure under feeding before of `g` at `s`, `g` lies within `f`'s feeding closure from `s`
on (`Flow.WithinFeedingFrom` of `Becoming.BoundedSignificance`: the chain's links lie in the `t` steps
from `s`, by `links_within` and `within_withinFeedingFrom`) and within `f`'s feeding closure read up to
`t` (`Flow.WithinFeedingUpTo` of `Becoming.Weightings`: a link of feeding before is a link of
`Flow.FedUpTo` read the other way round). A join told as one: two inclusions of links, passed to
closures. -/
theorem closure_timed {g f : F} {s t : Nat}
    (within : «所闭» (FeedsBefore L W members) (g, s) (f, t)) :
    L.WithinFeedingFrom W s f g ∧ L.WithinFeedingUpTo W f t g :=
  ⟨match «所闭当且仅当同一或及».mp within with
    | .inl same => Eq.subst (motive := fun z => L.WithinFeedingFrom W s z g) (congrArg Prod.fst same)
        (WithinClosure.refl g)
    | .inr reach => within_withinFeedingFrom (r := t)
        («及之所闭» _ _ (links_within reach (Nat.le_refl s) (Nat.le_add_left t s))),
   ⟨s, «所闭之逆».mp («所闭之单调» (S := «逆» (L.FedUpTo W))
    (fun _ _ step => ⟨Nat.le_of_lt step.2.2.1, step.2.2.2⟩) _ _ within)⟩⟩

/-- **Within every `r` steps gives collapsed**, where the stretch holds a window (`r ≤ N`): `g` lies
within `f`'s feeding closure with time collapsed. `within_withinFeedingFrom` at the first window, with
`Flow.WithinFeedingFrom.earlier` and `Flow.withinFeedingFrom_zero`. Without `r ≤ N` no window is asked
and nothing follows. -/
theorem ReachesWithin.collapsed {T N r : Nat} {g f : F} (room : r ≤ N)
    (within : ReachesWithin L W members T N r g f) : L.WithinFeeding W f g :=
  Flow.withinFeedingFrom_zero.mp (Flow.WithinFeedingFrom.earlier (Nat.zero_le _)
    (within_withinFeedingFrom (within 0 (by
      rw [Nat.zero_add]
      exact room))))

/-- **One piece in time is one piece with time collapsed**, where the stretch holds a window
(`w ≤ N`): every member lies within every member's feeding closure. `ReachesInTime.within` then
`ReachesWithin.collapsed`. The converse fails (`gave_once_apart_in_time`). -/
theorem OnePieceInTime.collapsed {T N w : Nat} (room : w ≤ N)
    (one : OnePieceInTime L W members T N w) :
    ∀ g, g ∈ members → ∀ f, f ∈ members → L.WithinFeeding W f g :=
  fun g inG f inF => ReachesWithin.collapsed room (ReachesInTime.within (one g inG f inF))

/-- **What stops giving to members reaches, from then on, no other member within any window.**
Premises: from step `s₀` on `h`, taking part, gives nothing to any condition a member then requires
(`quits`); `f ≠ h`; and some window of the stretch starts at or after `s₀` (`k + r ≤ N`,
`s₀ ≤ T + k`). Then `h` does not reach `f` within every `r` steps of the stretch: in that window a
chain from `h` would begin with a giving by `h` to a member's requirement (`«及之首步»`). The list need
not be closed under feeding: what `h` gives to formations outside it is not read. -/
theorem quits_not_reaching_within {s₀ : Nat} {h f : F}
    (quits : ∀ t x c, s₀ ≤ t → x ∈ members → W.requires t x c → h ∈ L.present t →
      ¬ 0 < L.give t h c)
    (apart : f ≠ h) {T N r k : Nat} (room : k + r ≤ N) (after : s₀ ≤ T + k) :
    ¬ ReachesWithin L W members T N r h f :=
  fun reaches => match «所闭当且仅当同一或及».mp (reaches k room) with
    | .inl same => apart same.symm
    | .inr reach => match «及之首步» reach with
      | ⟨y, _, inY, j, _, _, c, requires, present, gives⟩ =>
        quits (T + k + j) y c (Nat.le_trans after (Nat.le_add_right _ j)) inY requires present gives

/-- **What stops giving to members reaches, from then on, no other member in time.** Premises: from
step `s₀` on `h`, taking part, gives nothing to any condition a member then requires (`quits`);
`f ≠ h`; and the stretch holds a step `t` with `T + w ≤ t ≤ T + N` and `s₀ + w ≤ t`. Then `h` does not
reach `f` in time at window `w` on the stretch: `ReachesInTime.within`, then
`quits_not_reaching_within` at the window that ends at `t`. Where `quits` is read of every formation,
not only of members, it is the premise of `Flow.not_withinFeedingFrom` of
`Becoming.BoundedSignificance`, and the conclusion also follows from that law with `closure_timed` (by
the two statements). -/
theorem quits_not_reaching {s₀ : Nat} {h f : F}
    (quits : ∀ t x c, s₀ ≤ t → x ∈ members → W.requires t x c → h ∈ L.present t →
      ¬ 0 < L.give t h c)
    (apart : f ≠ h) {T N w t : Nat} (late : T + w ≤ t) (within : t ≤ T + N) (after : s₀ + w ≤ t) :
    ¬ ReachesInTime L W members T N w h f := by
  obtain ⟨d, at_⟩ := le_dest late
  subst at_
  exact fun reaches => quits_not_reaching_within quits apart (k := d)
    (Naturals.le_of_add_le_add_left (k := T) (by
      rw [← Nat.add_assoc T d w, Nat.add_right_comm T d w]
      exact within))
    (le_of_add_le_add_right w (by
      rw [Nat.add_right_comm T d w]
      exact after))
    (ReachesInTime.within reaches)

/-! ## Loops in time from joining -/

/-- **One piece within every `r` steps gives a loop in time through every member, within
`length · r`.** In a list of at most `n + 1` entries that is one piece within every `r` steps of the
`N` steps from `T`, with members `g ≠ f`: at every step `t` from `T + (n + 1) · r` through `T + N`
there is a step `s` with `t ≤ s + (n + 1) · r` and a loop in time from `g` giving at `s` back to `g`,
its last giving before `t` (`LoopInTime L W members g s t`). In the first of the `n + 1` windows
before `t`, `g` feeds a member `y` (the first link of the chain to `f`); in the `n` windows after, `y`
reaches `g` in time (`ReachesWithin.inTime`). No equality is decided. -/
theorem OnePieceWithin.loops {T N r n : Nat} (size : members.length ≤ n + 1)
    (one : OnePieceWithin L W members T N r) {g f : F} (inG : g ∈ members) (inF : f ∈ members)
    (apart : g ≠ f) :
    ∀ t, T + (n + 1) * r ≤ t → t ≤ T + N →
      ∃ s, t ≤ s + (n + 1) * r ∧ LoopInTime L W members g s t := by
  intro t late by_
  obtain ⟨d, at_⟩ := le_dest late
  subst at_
  have room : (n + 1) * r + d ≤ N := Naturals.le_of_add_le_add_left (k := T) (by
    rw [← Nat.add_assoc T ((n + 1) * r) d]
    exact by_)
  have first : d + r ≤ N := Nat.le_trans (by
    rw [Nat.add_comm d r, Nat.succ_mul n r]
    exact Nat.add_le_add_right (Nat.le_add_left r (n * r)) d) room
  match «所闭当且仅当同一或及».mp (one g inG f inF d first) with
  | .inl same => exact absurd same apart
  | .inr reach =>
    obtain ⟨y, _, inY, j, below, fed⟩ := «及之首步» reach
    have late' : T + n * r ≤ T + (n + 1) * r + d :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right r (Nat.le_succ n)) T)
        (Nat.le_add_right _ d)
    obtain ⟨s₂, near, closure⟩ :=
      ReachesWithin.inTime inY inG size (one y inY g inG) (T + (n + 1) * r + d) late' by_
    have start : T + d + r ≤ s₂ := le_of_add_le_add_right (n * r) (by
      rw [Nat.add_assoc (T + d) r (n * r), Nat.add_comm r (n * r), ← Nat.succ_mul n r,
        Nat.add_right_comm T d]
      exact near)
    have before : T + d + j < s₂ :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left below (T + d)) start
    exact ⟨T + d + j, by
      rw [Nat.add_right_comm T ((n + 1) * r) d]
      exact Nat.add_le_add_right (Nat.le_add_right (T + d) j) _,
      «及当且仅当一步而所闭».mpr ⟨(y, s₂), ⟨inG, inY, before, fed⟩, closure⟩⟩

/-- Two distinct formations reaching each other in time at windows `u` out and `v` back
give a loop through the first within `u + v` steps. -/
theorem ReachesInTime.loops {T N u v : Nat} {g f : F}
    (there : ReachesInTime L W members T N u g f) (back : ReachesInTime L W members T N v f g)
    (apart : g ≠ f) :
    ∀ t, T + (u + v) ≤ t → t ≤ T + N → ∃ s, t ≤ s + (u + v) ∧ LoopInTime L W members g s t := by
  intro t late by_
  obtain ⟨d, at_⟩ := le_dest late
  subst at_
  have mid : T + u + d + v = T + (u + v) + d :=
    (Nat.add_right_comm (T + u) d v).trans (congrArg (· + d) (Nat.add_assoc T u v))
  obtain ⟨s₁, near₁, closure₁⟩ := there (T + u + d) (Nat.le_add_right _ d)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right (T + u + d) v) (Nat.le_of_eq mid)) by_)
  obtain ⟨s₂, near₂, closure₂⟩ := back (T + (u + v) + d)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left v u) T) late) by_
  have join : T + u + d ≤ s₂ := le_of_add_le_add_right v (by
    rw [mid]
    exact near₂)
  match «所闭当且仅当同一或及».mp closure₁ with
  | .inl same => exact absurd (congrArg Prod.fst same) apart
  | .inr reach =>
    exact ⟨s₁, by
      rw [← mid, ← Nat.add_assoc s₁ u v]
      exact Nat.add_le_add_right near₁ v,
      closure₂ (fun z => «及» (FeedsBefore L W members) (g, s₁) z)
        (fun _ _ reached step => «及之传递» reached (.one step)) (reach_later reach join)⟩

/-- In a list one piece in time, go to a distinct member and back at the same window. -/
theorem OnePieceInTime.loops {T N w : Nat} (one : OnePieceInTime L W members T N w) {g f : F}
    (inG : g ∈ members) (inF : f ∈ members) (apart : g ≠ f) :
    ∀ t, T + (w + w) ≤ t → t ≤ T + N → ∃ s, t ≤ s + (w + w) ∧ LoopInTime L W members g s t :=
  ReachesInTime.loops (one g inG f inF) (one f inF g inG) apart

/-! ## Collapsed joining that recurs; who gives in each window -/

/-- **Collapsed reaching whose feedings recur is reaching within every `r` steps.** Premises: the list
is closed under feeding; every feeding of a member (by any formation, at any step) occurs at one of the
`r` steps from `T + k`, for every `k` with `k + r ≤ N` (`recurs`); `f` is a member; `g` lies within
`f`'s feeding closure with time collapsed. Then `g` reaches `f` within every `r` steps of the stretch.
A corollary by monotonicity of closure: `recurs` makes every feeding of a member a link of every
window and `closed` keeps the collapsed chain among members; the work of the window is in
`ReachesWithin.inTime`. Sufficient. The premise is strong: it reads feeding over every step, also
outside the stretch. The closed three-place ring in `joined_without_every_link_recurring` has one
extra feeding only at step zero. -/
theorem ReachesWithin.of_recurs {T N r : Nat} {g f : F}
    (closed : L.FedClosed W (fun f => f ∈ members))
    (recurs : ∀ x, x ∈ members → ∀ y, L.FedFrom W x y → ∀ k, k + r ≤ N →
      FeedsWithin L W (T + k) r y x)
    (inF : f ∈ members) (collapsed : L.WithinFeeding W f g) : ReachesWithin L W members T N r g f :=
  fun k room =>
    (collapsed (fun z => z ∈ members ∧ «所闭» (StepIn members (FeedsWithin L W (T + k) r)) z f)
      (fun x y ⟨inX, reached⟩ fed =>
        have inY := closed x y inX fed
        ⟨inY, «所闭之传递» («缘在所闭» ⟨inY, inX, recurs x inX y fed k room⟩) reached⟩)
      ⟨inF, «所闭之自反» _ f⟩).2

/-- **One piece with time collapsed, its feedings recurring within every `r` steps, is one piece in
time at `(length - 1) · r`.** Premises: the list, of at most `n + 1` entries, is closed under feeding;
every member lies within every member's feeding closure; every feeding of a member occurs at one of
every `r` consecutive steps of the stretch (`recurs`). Then the list is one piece in time at window
`n · r` on the stretch: `ReachesWithin.of_recurs` then `OnePieceWithin.inTime`. `recurs` cannot be
dropped (`gave_once_apart_in_time`: `GaveOnce.lapsed` meets `closed`, `one` and `size` at `n = 1` and
is not one piece in time at any window shorter than the stretch; by the two statements). The window
is attained on the stretch from zero ending at `(m + 2) · (cap + 1) - 1`, with `m + 2` places
and budget `m + 2` (`rotation_recurring`, `rotation_window_attained`; by the two statements). -/
theorem one_piece_in_time_of_recurring {T N r n : Nat}
    (closed : L.FedClosed W (fun f => f ∈ members))
    (one : ∀ g, g ∈ members → ∀ f, f ∈ members → L.WithinFeeding W f g)
    (recurs : ∀ x, x ∈ members → ∀ y, L.FedFrom W x y → ∀ k, k + r ≤ N →
      FeedsWithin L W (T + k) r y x)
    (size : members.length ≤ n + 1) : OnePieceInTime L W members T N (n * r) :=
  OnePieceWithin.inTime size fun g inG f inF =>
    ReachesWithin.of_recurs closed recurs inF (one g inG f inF)

/-- **In a list one piece within every `r` steps, within every `r` steps every member feeds another
and is fed by another.** Where equality of formations is decided, in a list one piece within every `r`
steps of the stretch with two distinct members `a`, `b`: for every `k` with `k + r ≤ N` and every
member `f`, at one of the `r` steps from `T + k`, `f` gives to a condition some other member then
requires, and at one of them some other member gives to a condition `f` then requires. It is
`WhatLasts.one_forward_feeds_and_fed` read in each window (`WhatLasts.first_to_other`,
`WhatLasts.last_from_other`). Unlike the collapsed law it asks no closedness: membership is inside the
windowed link. -/
theorem OnePieceWithin.feeds_and_fed [DecidableEq F] {T N r : Nat}
    (one : OnePieceWithin L W members T N r) {a b : F} (inA : a ∈ members) (inB : b ∈ members)
    (apart : a ≠ b) :
    ∀ k, k + r ≤ N → ∀ f, f ∈ members →
      (∃ x, x ∈ members ∧ x ≠ f ∧ FeedsWithin L W (T + k) r f x) ∧
      (∃ x, x ∈ members ∧ x ≠ f ∧ FeedsWithin L W (T + k) r x f) :=
  fun k room f inF =>
    have other : ∃ g, g ∈ members ∧ g ≠ f :=
      if same : a = f then ⟨b, inB, fun bf => apart (same.trans bf.symm)⟩ else ⟨a, inA, same⟩
    match other with
    | ⟨g, inG, apartG⟩ =>
      ⟨match «所闭当且仅当同一或及».mp (one f inF g inG k room) with
        | .inl same => absurd same.symm apartG
        | .inr reach => match first_to_other reach (fun fg => apartG fg.symm) with
          | ⟨x, step, away, _⟩ => ⟨x, step.2.1, away, step.2.2⟩,
       match «所闭当且仅当同一或及».mp (one g inG f inF k room) with
        | .inl same => absurd same apartG
        | .inr reach => match last_from_other reach apartG with
          | ⟨x, _, away, step⟩ => ⟨x, step.1, away, step.2.2⟩⟩

end Laws

/-! ## Under the lasting premises: one renewer for each consumed condition, the renewers a ring -/

section Lasting

variable {L : Flow F C} {W : Web F C} {members : List F}
variable {T N w : Nat} (need : F → C) (giver : F → F)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (keeps : ∀ f ∈ members, ∀ k, k + w ≤ N →
      W.level (T + k) (need f) < W.level (T + k + w) (need f) + w)
    (sole : ∀ f, f ∈ members → ∀ k, k < N → ∀ h, h ∈ L.present (T + k) →
      0 < L.give (T + k) h (need f) → h = giver f)

include closed balances consumes keeps sole

/-- **A sole renewer feeds within every `w` steps.** Under the premises of
`WhatLasts.fed_within_window` (a list closed under feeding whose members each consume, at every step of
the `N` from `T`, a required condition `need f` that balances there and falls by less than `w` across
any `w` steps), where at every step of the stretch whatever, taking part, gives to `need f` is
`giver f` (`sole`): for every member `f` and every `k` with `k + w ≤ N`, `giver f` is a member and
feeds `f` at one of the `w` steps from `T + k`. -/
theorem sole_giver_within :
    ∀ f, f ∈ members → ∀ k, k + w ≤ N →
      StepIn members (FeedsWithin L W (T + k) w) (giver f) f := by
  intro f member k room
  obtain ⟨g, k', below, before, near, feeds, gives⟩ :=
    fed_within_window need closed balances consumes keeps f member (T + k + w)
      (Nat.add_le_add_right (Nat.le_add_right T k) w) (by
        rw [Nat.add_assoc T k w]
        exact Nat.add_le_add_left room T)
  have present : g ∈ L.present (T + k') := match feeds.2.2.2 with
    | ⟨_, _, _, present, _⟩ => present
  have same : g = giver f := sole f member k' below g present gives
  subst same
  exact link_within feeds (le_of_add_le_add_right w near) before

/-- **One renewer for each consumed condition, the renewers a ring: one piece within every `w`
steps.** Under the premises of `sole_giver_within`, where every member lies within every member's
closure under "is the giver of, to a member" (`ring`), the list is one piece within every `w` steps
of the stretch: each link of the ring is a link of every window. `OnePieceWithin.inTime` and
`OnePieceWithin.loops` then give one piece in time at `(length - 1) · w` and, where the list has two
distinct members, a loop in time through every member within `length · w`. A sufficient premise;
`ring` cannot be dropped (`two_pairs_loops_apart_in_time`, by the statements). -/
theorem lasting_ring_within
    (ring : ∀ g, g ∈ members → ∀ f, f ∈ members →
      «所闭» (fun x y => y ∈ members ∧ x = giver y) g f) : OnePieceWithin L W members T N w :=
  fun g inG f inF k room =>
    «所闭之单调» (fun _ y link =>
        Eq.subst (motive := fun z => StepIn members (FeedsWithin L W (T + k) w) z y) link.2.symm
          (sole_giver_within need giver closed balances consumes keeps sole y link.1 k room))
      g f (ring g inG f inF)

end Lasting

/-! ## Time-collapsed joining does not give joining in time -/

namespace GaveOnce

/-- One shared condition standing at two; each formation requires it, needs one unit, is active and
draws on it. -/
def web : Web Bool Unit :=
  ⟨fun _ _ => 2, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => 1, fun _ _ _ => True⟩

/-- Both take one unit a step and both give one. -/
def steady : Flow Bool Unit :=
  ⟨fun _ => [true, false], fun _ _ _ => 1, fun _ _ _ => 1⟩

/-- Both take one unit a step. At step zero both give one; from step one `true` gives two and `false`
nothing. -/
def lapsed : Flow Bool Unit :=
  ⟨fun _ => [true, false], fun _ _ _ => 1,
    fun t f _ => match t with
      | 0 => 1
      | _ + 1 => bif f then 2 else 0⟩

end GaveOnce

open GaveOnce in
/-- **Everything the totals show the same, joined with time collapsed; in time, one joined and one
apart.** On `GaveOnce.web`, take the flow where both formations give one unit a step (`steady`) and
the flow where both give one at step zero and from step one `true` gives two and `false` nothing
(`lapsed`). They have the same formations taking part and the same takes, and take from and give to
the condition the same totals at every step; both balance. In `lapsed` only active formations give and
take, activity needs support, the list is closed under feeding, each formation at every step requires
the condition, takes part and takes from it, and the condition stands at most two. In both flows every
formation lies within every formation's feeding closure, every formation feeds every formation, and
every two share a need. In `lapsed`, `true` feeds itself before every next step (the loop in time
stated is that one link), and `false` gives nothing at any step after step zero. `steady` is one piece
in time at window one on every stretch. In `lapsed`, on every stretch of more than `r` steps, some width-`r` block lacks reach from the one-time giver to the continuing giver
(`quits_not_reaching_within` at `s₀ = 1`), and ordered reach fails at some eligible endpoint
(`quits_not_reaching`). -/
theorem gave_once_apart_in_time :
    (∀ t, steady.present t = lapsed.present t) ∧ (∀ t f x, steady.take t f x = lapsed.take t f x) ∧
    (∀ t x, steady.taken t x = lapsed.taken t x ∧ steady.given t x = lapsed.given t x) ∧
    steady.Balances web ∧ lapsed.Balances web ∧
    lapsed.Acting web ∧ lapsed.Taking web ∧ web.Dependent ∧
    lapsed.FedClosed web (fun f => f ∈ [true, false]) ∧
    (∀ t f, web.requires t f () ∧ f ∈ lapsed.present t ∧ 0 < lapsed.take t f ()) ∧
    (∀ t x, web.level t x ≤ 2) ∧
    steady.MutuallyFed web ∧ lapsed.MutuallyFed web ∧
    (∀ g f, Feeds steady web g f ∧ Feeds lapsed web g f) ∧
    (∀ f g, SharesNeed steady web [true, false] f g ∧ SharesNeed lapsed web [true, false] f g) ∧
    (∀ s, LoopInTime lapsed web [true, false] true s (s + 1)) ∧
    (∀ t x, lapsed.give (t + 1) false x = 0) ∧
    (∀ T N, OnePieceInTime steady web [true, false] T N 1) ∧
    (∀ T N r, r < N → ¬ ReachesWithin lapsed web [true, false] T N r false true) ∧
    (∀ T N w, w < N → ¬ ReachesInTime lapsed web [true, false] T N w false true) := by
  have totals : ∀ t x, steady.taken t x = lapsed.taken t x ∧ steady.given t x = lapsed.given t x :=
    fun t _ => ⟨rfl, match t with
      | 0 => rfl
      | _ + 1 => rfl⟩
  have balanced : steady.Balances web := fun _ _ => rfl
  have gives : ∀ s, 0 < lapsed.give s true () := fun s => match s with
    | 0 => Nat.zero_lt_one
    | _ + 1 => Nat.succ_pos 1
  have shares : ∀ f g, SharesNeed steady web [true, false] f g := fun f g =>
    ⟨ListTests.mem_bools f, ListTests.mem_bools g, (), 0, 1, fun k _ x _ => balanced (0 + k) x,
      fun _ _ => ⟨trivial, trivial⟩, fun _ _ => Nat.succ_pos 1, Nat.lt_succ_self 2⟩
  have quits : ∀ t x c, 1 ≤ t → x ∈ [true, false] → web.requires t x c →
      false ∈ lapsed.present t → ¬ 0 < lapsed.give t false c :=
    fun t _ _ from_ _ _ _ => match t, from_ with
      | 0, from_ => absurd from_ (Nat.not_succ_le_zero 0)
      | _ + 1, _ => Nat.lt_irrefl 0
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, totals, balanced, ?_, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ _ => Nat.le_succ 1,
    fun _ y _ _ => ListTests.mem_bools y,
    fun _ f => ⟨trivial, ListTests.mem_bools f, Nat.zero_lt_one⟩, fun _ _ => Nat.le_refl 2,
    Flow.feeding_whole_of_common (t := 0) (c := ()) fun g =>
      ⟨ListTests.mem_bools g, trivial, Nat.zero_lt_one⟩,
    Flow.feeding_whole_of_common (t := 0) (c := ()) fun g =>
      ⟨ListTests.mem_bools g, trivial, Nat.zero_lt_one⟩,
    fun g _ => ⟨⟨0, rfl, (), trivial, ListTests.mem_bools g, Nat.zero_lt_one⟩,
      ⟨0, rfl, (), trivial, ListTests.mem_bools g, Nat.zero_lt_one⟩⟩,
    fun f g => ⟨shares f g, SharesNeed.of_totals (fun t x => (totals t x).1)
      (fun t x => (totals t x).2) (shares f g)⟩,
    fun s => .one ⟨.head _, .head _, Nat.lt_succ_self s, rfl, (), trivial, .head _, gives s⟩,
    fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro t c
    match t with
    | 0 => rfl
    | _ + 1 => rfl
  · intro T N g inG f inF t late _
    obtain ⟨d, at_⟩ := le_dest late
    have next : t = T + d + 1 := at_.trans (Nat.add_right_comm T 1 d)
    exact ⟨T + d, Nat.le_of_eq next, «缘在所闭» ⟨inG, inF,
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (T + d)) (Nat.le_of_eq next.symm), rfl, (), trivial,
      ListTests.mem_bools g, Nat.zero_lt_one⟩⟩
  · intro T N r room
    exact quits_not_reaching_within (s₀ := 1) (k := 1) quits (fun same => Bool.noConfusion same)
      (by
        rw [Nat.add_comm 1 r]
        exact Nat.succ_le_of_lt room)
      (Nat.le_add_left 1 T)
  · intro T N w room
    exact quits_not_reaching (s₀ := 1) (t := T + w + 1) quits
      (fun same => Bool.noConfusion same) (Nat.le_add_right (T + w) 1)
      (Nat.add_le_add_left (Nat.succ_le_of_lt room) T)
      (Nat.succ_le_succ (Nat.le_add_left w T) |> fun le => by
        rw [Nat.add_comm 1 w]
        exact le)

open GaveOnce in
/-- **No condition on the totals, the shared needs and the feeding relation with time collapsed
decides uniform joining in time.** No condition on the participating formations, their individual
takes, the totals taken and given at every step,
on which members share a need (`WhatLasts.SharesNeed`) and on which formation feeds which at some step
(`WhatLasts.Feeds`), reading each only up to equal values and equivalent links, holds of exactly those
balanced flows on `GaveOnce.web` that are one piece in time at some window on every stretch: the two
flows of `gave_once_apart_in_time` give it the same values and links and differ in joining in time.
The timed counterpart of `WhatLasts.no_shared_need_condition_decides_forward`, with the collapsed
feeding relation, and so its closure, also given to the condition. It is that witness put as the
answer to whether the collapsed reading decides the timed one. -/
theorem no_collapsed_condition_decides_in_time :
    ¬ ∃ P : (Nat → List Bool) → (Nat → Bool → Unit → Nat) → (Nat → Unit → Nat) →
        (Nat → Unit → Nat) → (Bool → Bool → Prop) → (Bool → Bool → Prop) → Prop,
      (∀ xs xs' take take' a a' b b' R R' S S',
        (∀ t, xs t = xs' t) → (∀ t f c, take t f c = take' t f c) →
        (∀ t x, a t x = a' t x) → (∀ t x, b t x = b' t x) →
        (∀ f g, R f g ↔ R' f g) → (∀ g f, S g f ↔ S' g f) →
        P xs take a b R S → P xs' take' a' b' R' S') ∧
      ∀ L : Flow Bool Unit, L.Balances web →
        (P L.present L.take L.taken L.given (SharesNeed L web [true, false]) (Feeds L web) ↔
          ∃ w, ∀ T N, OnePieceInTime L web [true, false] T N w) :=
  fun ⟨_, respects, decides⟩ =>
    match gave_once_apart_in_time with
    | ⟨samePresent, sameTake, same, balancedS, balancedL, _, _, _, _, _, _, _, _, feeds, shares,
        _, _, joined, _, apart⟩ =>
      match (decides lapsed balancedL).mp
          (respects _ _ _ _ _ _ _ _ _ _ _ _ samePresent sameTake
            (fun t x => (same t x).1) (fun t x => (same t x).2)
            (fun f g => ⟨fun _ => (shares f g).2, fun _ => (shares f g).1⟩)
            (fun g f => ⟨fun _ => (feeds g f).2, fun _ => (feeds g f).1⟩)
            ((decides steady balancedS).mpr ⟨1, joined⟩)) with
      | ⟨w, one⟩ =>
        apart 0 (w + 1) w (Nat.lt_succ_self w)
          (one 0 (w + 1) false (.tail _ (.head _)) true (.head _))

/-! ## Loops in time through every member, yet apart -/

open TwoPairs in
/-- **Loops in time through every member do not join.** In the two pairs of `Becoming.WhatLasts`
(`TwoPairs`: four formations, each taking one unit of its own condition and giving one to its
partner's at every step): every member lies on a loop in time within two steps, from every step;
whatever gives to a member's condition is its partner; and on every stretch that holds a window, no
member of one pair reaches a member of the other within every `r` steps, nor in time at window `r`
(`ReachesWithin.collapsed` against `two_pairs_last_apart`). So the converses of `OnePieceWithin.loops`
and `OnePieceInTime.loops` fail. With `two_pairs_last_apart` (the list is closed under feeding,
balances, consumes at every step and holds each condition at one) the pairs meet every premise of
`lasting_ring_within` at `giver := partner` and window two but `ring`, which cannot be dropped (by the
statements, with `WhatLasts.keeps_of_capped`). -/
theorem two_pairs_loops_apart_in_time :
    (∀ f s, LoopInTime flow web all f s (s + 2)) ∧
    (∀ t h f, h ∈ flow.present t → 0 < flow.give t h f → h = partner f) ∧
    (∀ T N r f g, r ≤ N → f.1 ≠ g.1 → ¬ ReachesWithin flow web all T N r g f) ∧
    (∀ T N w f g, w ≤ N → f.1 ≠ g.1 → ¬ ReachesInTime flow web all T N w g f) := by
  have back : ∀ f : Bool × Bool, partner (partner f) = f := fun f => match f with
    | (_, true) => rfl
    | (_, false) => rfl
  have apart : ∀ T N r f g, r ≤ N → f.1 ≠ g.1 → ¬ ReachesWithin flow web all T N r g f :=
    fun _ _ _ f g room other within =>
      two_pairs_last_apart.2.2.2.2.1 f g other (ReachesWithin.collapsed room within)
  have first : ∀ f s, FeedsBefore flow web all (f, s) (partner f, s + 1) := fun f s =>
    ⟨listed f, listed (partner f), Nat.lt_succ_self s, rfl, partner f, rfl, listed f, by
      show 0 < (if partner f = partner f then 1 else 0)
      rw [if_pos rfl]
      exact Nat.zero_lt_one⟩
  have second : ∀ f s, FeedsBefore flow web all (partner f, s + 1) (f, s + 2) := fun f s =>
    ⟨listed (partner f), listed f, Nat.lt_succ_self (s + 1), rfl, f, rfl, listed (partner f), by
      show 0 < (if f = partner (partner f) then 1 else 0)
      rw [if_pos (back f).symm]
      exact Nat.zero_lt_one⟩
  refine ⟨fun f s => .more (first f s) (.one (second f s)), ?_, apart,
    fun T N w f g room other reaches => apart T N w f g room other (ReachesInTime.within reaches)⟩
  · intro t h f _ gives
    change 0 < (if f = partner h then 1 else 0) at gives
    match decEq f (partner h) with
    | isTrue same => exact (back h).symm.trans (congrArg partner same.symm)
    | isFalse other =>
      rw [if_neg other] at gives
      exact absurd gives (Nat.lt_irrefl 0)

/-! ## The window is attained: the rotation -/

/-- **Round the circle every place is reached from every place** along "the one before": in the
rotation's circle of `n` places, each place lies within each place's closure under the relation that
links `Rotation.prev n y` to `y` for `y` below `n`. Up one place a link to place `n - 1`, then to place
zero, then up. -/
theorem rotation_ring {n : Nat} : ∀ g, g ∈ Undecided.upto n → ∀ f, f ∈ Undecided.upto n →
    «所闭» (fun x y => y ∈ Undecided.upto n ∧ x = Rotation.prev n y) g f := by
  intro g inG f inF
  have up : ∀ x d, x + d < n →
      «所闭» (fun x y => y ∈ Undecided.upto n ∧ x = Rotation.prev n y) x (x + d) := by
    intro x d
    induction d with
    | zero =>
      intro _
      exact «所闭之自反» _ _
    | succ d ih =>
      intro below
      exact «所闭之传递» (ih (Nat.lt_of_succ_lt below))
        («缘在所闭» ⟨Undecided.mem_upto below, (Rotation.prev_of (.inr rfl)).symm⟩)
  have low : g < n := PacedStock.upto_lt inG
  obtain ⟨e, at_⟩ := le_dest low
  have wrap : g + e + 1 = n := (Nat.add_right_comm g e 1).trans at_.symm
  have toTop := up g e (Nat.lt_of_lt_of_le (Nat.lt_succ_self (g + e)) (Nat.le_of_eq wrap))
  have toZero : «所闭» (fun x y => y ∈ Undecided.upto n ∧ x = Rotation.prev n y) (g + e) 0 :=
    «缘在所闭» ⟨Undecided.mem_upto (Nat.lt_of_le_of_lt (Nat.zero_le g) low),
      (Rotation.prev_of (.inl ⟨rfl, wrap⟩)).symm⟩
  have toF := up 0 f (by
    rw [Nat.zero_add]
    exact PacedStock.upto_lt inF)
  rw [Nat.zero_add] at toF
  exact «所闭之传递» («所闭之传递» toTop toZero) toF

/-- **A rotation, while its gifts last, meets the lasting premises with one renewer for each
condition.** The rotation of `n` formations round a circle (`Rotation.flow n n id id E cap` on
`Rotation.web cap`), on the `N` steps from step zero with `N < E · (cap + 1)`: the list is closed
under feeding; each place's condition balances and is consumed at every step of the stretch, and
falls by less than `cap + 1` across any `cap + 1` steps of it (`Rotation.premises`,
`WhatLasts.keeps_of_capped`); and whatever gives to a place's condition is the place before
(`Rotation.prev`). These are the premises of `sole_giver_within` at `need := id`,
`giver := Rotation.prev n`, `w := cap + 1`. -/
theorem rotation_lasting (n E cap N : Nat) (lasts : N < E * (cap + 1)) :
    (Rotation.flow n n id id E cap).FedClosed (Rotation.web cap) (fun f => f ∈ Undecided.upto n) ∧
    (∀ f ∈ Undecided.upto n, ∀ k, k < N →
      (Rotation.flow n n id id E cap).BalancesOn (Rotation.web cap) [f] (0 + k)) ∧
    (∀ f ∈ Undecided.upto n, ∀ k, k < N →
      (Rotation.web cap).requires (0 + k) f f ∧ f ∈ (Rotation.flow n n id id E cap).present (0 + k) ∧
        0 < (Rotation.flow n n id id E cap).take (0 + k) f f) ∧
    (∀ f ∈ Undecided.upto n, ∀ k, k + (cap + 1) ≤ N →
      (Rotation.web cap).level (0 + k) f < (Rotation.web cap).level (0 + k + (cap + 1)) f + (cap + 1)) ∧
    (∀ f, f ∈ Undecided.upto n → ∀ k, k < N → ∀ h,
      h ∈ (Rotation.flow n n id id E cap).present (0 + k) →
      0 < (Rotation.flow n n id id E cap).give (0 + k) h f → h = Rotation.prev n f) :=
  match Rotation.premises n n (q := id) (head := id) E cap (fun _ below => below)
      (fun _ below => below) with
  | ⟨closed, balances, consumes, capped⟩ =>
    ⟨closed,
      fun f inside k below =>
        balances f inside k (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt below) lasts),
      fun f inside k _ => consumes f inside k,
      keeps_of_capped (need := fun f => f) (N := N) fun f inside k _ => capped f inside k,
      fun f inside k _ h present gives =>
        (Rotation.link (a := (h, 0 + k)) (b := (f, 0 + k + 1)) (q := id) (head := id)
          (n := n) (k := n) (E := E) (cap := cap)
          ⟨present, inside, Nat.lt_succ_self _, rfl, f, rfl, present, gives⟩).1⟩

/-- **A rotation, while its gifts last, is one piece within every `cap + 1` steps.** The rotation of
`n` formations round a circle, on the `N` steps from step zero with `N < E · (cap + 1)`: it meets the
lasting premises with the place before as each place's one renewer (`rotation_lasting`), and the
places form a ring (`rotation_ring`); `lasting_ring_within` applies. -/
theorem rotation_one_piece_within (n E cap N : Nat) (lasts : N < E * (cap + 1)) :
    OnePieceWithin (Rotation.flow n n id id E cap) (Rotation.web cap) (Undecided.upto n) 0 N
      (cap + 1) :=
  match rotation_lasting n E cap N lasts with
  | ⟨closed, balances, consumes, keeps, sole⟩ =>
    lasting_ring_within (T := 0) (N := N) (w := cap + 1) (fun f => f) (Rotation.prev n) closed
      balances consumes keeps sole rotation_ring

/-- **A rotation, while its gifts last, meets the premises of the recurrence form.** The rotation of
`n` formations at capacity `cap`, on the `N` steps from step zero with `N < E · (cap + 1)` and
`cap + 1 ≤ N`: the list is closed under feeding; every place lies within every place's feeding closure
with time collapsed (`rotation_one_piece_within`, `ReachesWithin.collapsed`); and every feeding of a
place, at any step, occurs at one of every `cap + 1` consecutive steps of the stretch: what feeds a
place is the place before, which refills it in every window (`sole_giver_within`). These are the
premises `closed`, `one` and `recurs` of `one_piece_in_time_of_recurring` at `r = cap + 1`. -/
theorem rotation_recurring (n E cap N : Nat) (lasts : N < E * (cap + 1)) (room : cap + 1 ≤ N) :
    (Rotation.flow n n id id E cap).FedClosed (Rotation.web cap) (fun f => f ∈ Undecided.upto n) ∧
    (∀ g, g ∈ Undecided.upto n → ∀ f, f ∈ Undecided.upto n →
      (Rotation.flow n n id id E cap).WithinFeeding (Rotation.web cap) f g) ∧
    (∀ x, x ∈ Undecided.upto n → ∀ y,
      (Rotation.flow n n id id E cap).FedFrom (Rotation.web cap) x y → ∀ k, k + (cap + 1) ≤ N →
        FeedsWithin (Rotation.flow n n id id E cap) (Rotation.web cap) (0 + k) (cap + 1) y x) :=
  match rotation_lasting n E cap N lasts with
  | ⟨closed, balances, consumes, keeps, sole⟩ =>
    ⟨closed,
      fun g inG f inF =>
        ReachesWithin.collapsed room (rotation_one_piece_within n E cap N lasts g inG f inF),
      fun x inX y fed k room' => by
        obtain ⟨t, same, c, required, present, gives⟩ := fed
        have fromPrev : y = Rotation.prev n x := (Rotation.link (a := (y, t)) (b := (x, t + 1))
          (q := id) (head := id) (n := n) (k := n) (E := E) (cap := cap)
          ⟨present, inX, Nat.lt_succ_self _, same, c, required, present, gives⟩).1
        rw [fromPrev]
        exact (sole_giver_within (T := 0) (N := N) (w := cap + 1) id (Rotation.prev n)
          closed balances consumes keeps sole x inX k room').2.2⟩

/-- **In a rotation a chain in time from place one to place zero that ends by step
`n · (cap + 1) - 1` starts at step `cap`.** Each link ending by that step is a refill with
fewer than `n - 1` refills done (`Rotation.link`, `Rotation.refills_bound`,
`FiniteCycles.within_end`), so the chain is one of `Rotation.Step n n cap`, which moves one place a
refill (`Rotation.chain`): from place one to place zero takes `n - 1` refills, so none is done before
the chain's first, and its step is `cap` (`Rotation.clock`). Whatever `E`. -/
theorem rotation_reach_not_sooner {n E cap s t : Nat}
    (reach : «及» (FeedsBefore (Rotation.flow n n id id E cap) (Rotation.web cap) (Undecided.upto n))
      (1, s) (0, t)) (ending : t + 1 ≤ n * (cap + 1)) : s = cap := by
  obtain ⟨_, path⟩ := within_end
    (R := FeedsBefore (Rotation.flow n n id id E cap) (Rotation.web cap) (Undecided.upto n))
    (fun _ _ step => step.2.2.1) reach
  have steps : «及» (Rotation.Step n n cap) (1, s) (0, t) := «及之单调»
    (fun _ _ ⟨step, by_⟩ => match Rotation.link step with
      | ⟨fromPrev, fromLow, toLow, before, atRefill, _⟩ =>
        ⟨fromLow, toLow, fromPrev.symm, before, atRefill,
          Rotation.refills_bound (Nat.lt_of_lt_of_le
            (Nat.succ_lt_succ (Nat.lt_of_lt_of_le before by_)) ending) atRefill⟩)
    _ _ path
  obtain ⟨_, atRefill, m, _, fewer, place⟩ := Rotation.chain (Nat.le_refl n) steps
  have atRefill' : Rotation.phase cap s = cap := atRefill
  have fewer' : Rotation.refills cap s + m < n := fewer
  match place with
  | .inl ahead =>
    have ahead' : 0 = 1 + m := ahead
    exact absurd (ahead'.trans (Nat.add_comm 1 m)).symm (Naturals.succ_ne_zero m)
  | .inr round =>
    have round' : 0 + n = 1 + m := round
    have size : n = m + 1 := ((Nat.zero_add n).symm.trans round').trans (Nat.add_comm 1 m)
    have none : Rotation.refills cap s ≤ 0 := le_of_add_le_add_right m (by
      rw [Nat.zero_add]
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le fewer' (Nat.le_of_eq size)))
    have zero : Rotation.refills cap s = 0 := Nat.le_antisymm none (Nat.zero_le _)
    have clock := Rotation.clock cap s
    rw [zero, atRefill', Nat.zero_mul, Nat.zero_add] at clock
    exact clock

/-- On a stretch from zero reaching step `(m + 2) * (cap + 1) - 1`, place one cannot
reach place zero in time at a smaller window than `(m + 1) * (cap + 1)`, for any gift budget. -/
theorem rotation_not_reaching_sooner (m E cap N w : Nat)
    (short : w < (m + 1) * (cap + 1)) (room : (m + 2) * (cap + 1) ≤ N + 1) :
    ¬ ReachesInTime (Rotation.flow (m + 2) (m + 2) id id E cap) (Rotation.web cap)
      (Undecided.upto (m + 2)) 0 N w 1 0 := by
  intro reaches
  have last : (m + 2) * cap + (m + 1) + 1 = (m + 2) * (cap + 1) := (Nat.mul_succ (m + 2) cap).symm
  have short' : w + (cap + 1) < (m + 2) * cap + (m + 1) + 1 := by
    rw [last, Nat.succ_mul (m + 1)]
    exact Nat.add_lt_add_right short _
  obtain ⟨s, near, closure⟩ := reaches ((m + 2) * cap + (m + 1))
    (by
      rw [Nat.zero_add]
      exact Nat.le_trans (Nat.le_add_right w (cap + 1)) (Nat.le_of_lt_succ short'))
    (by
      rw [Nat.zero_add]
      exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq last) room))
  match «所闭当且仅当同一或及».mp closure with
  | .inl same => exact absurd (congrArg Prod.fst same) (Naturals.succ_ne_zero 0)
  | .inr reach =>
    have early : s ≤ cap := Nat.le_of_eq (rotation_reach_not_sooner reach (Nat.le_of_eq last))
    have bound : (m + 2) * cap + (m + 1) + 1 ≤ w + (cap + 1) :=
      Nat.succ_le_succ (Nat.le_trans near
        (Nat.le_trans (Nat.add_le_add_right early w) (Nat.le_of_eq (Nat.add_comm cap w))))
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt bound short')

/-- With `m + 2` members and the same gift budget, the window `(m + 1) * (cap + 1)`
works and every smaller window fails on the very same stretch. -/
theorem rotation_window_attained (m cap : Nat) :
    let n := m + 2
    let L := Rotation.flow n n id id n cap
    let xs := Undecided.upto n
    let N := n * cap + (m + 1)
    OnePieceInTime L (Rotation.web cap) xs 0 N ((m + 1) * (cap + 1)) ∧
      ∀ w, w < (m + 1) * (cap + 1) → ¬ OnePieceInTime L (Rotation.web cap) xs 0 N w := by
  dsimp only
  have ends : (m + 2) * cap + (m + 1) + 1 = (m + 2) * (cap + 1) :=
    (Nat.mul_succ (m + 2) cap).symm
  refine ⟨OnePieceWithin.inTime (Nat.le_of_eq (Undecided.upto_length (m + 2)))
    (rotation_one_piece_within _ _ _ _ (Nat.le_of_eq ends)), ?_⟩
  intro w short one
  exact rotation_not_reaching_sooner m (m + 2) cap _ w short (Nat.le_of_eq ends.symm)
    (one 1 (Undecided.mem_upto (Nat.succ_lt_succ (Nat.succ_pos m)))
      0 (Undecided.mem_upto (Nat.succ_pos _)))

/-- The same rotation with a refill available on every turn. -/
def perpetualRotation (n cap : Nat) : Flow Nat Nat :=
  { Rotation.flow n n id id 0 cap with
    give := fun t => (Rotation.flow n n id id (Rotation.refills cap t + 2) cap).give t }

/-- Before the finite budget runs out, the perpetual and finite rotations have the same feedings. -/
theorem rotation_fedBy_prefix {n E cap t x y : Nat} (room : t + 1 < E * (cap + 1)) :
    (perpetualRotation n cap).FedBy (Rotation.web cap) (x, t) (y, t) ↔
      (Rotation.flow n n id id E cap).FedBy (Rotation.web cap) (x, t) (y, t) := by
  have same : Rotation.pulse (Rotation.refills cap t + 2) cap t = Rotation.pulse E cap t := by
    unfold Rotation.pulse
    if fires : Rotation.phase cap t = cap then
      rw [if_pos ⟨fires, Nat.lt_succ_self _⟩, if_pos ⟨fires, Rotation.refills_bound room fires⟩]
    else
      rw [if_neg (fun h => fires h.1), if_neg (fun h => fires h.1)]
  unfold Flow.FedBy
  change (_ ∧ ∃ c, _ ∧ _ ∧ 0 < (if Rotation.prev n c = y then
    Rotation.pulse (Rotation.refills cap t + 2) cap t else 0)) ↔ _
  rw [same]
  exact Iff.rfl

/-- The factor is attained even for a single flow read on every stretch. At each size and
positive period the perpetual rotation joins within each period on all stretches, and its least
uniform in-time window is the number of other places times the period. -/
theorem rotation_uniform_window_attained (m cap : Nat) :
    let n := m + 2
    let L := perpetualRotation n cap
    let W := Rotation.web cap
    let xs := Undecided.upto n
    let width := (m + 1) * (cap + 1)
    (∀ T N, OnePieceWithin L W xs T N (cap + 1)) ∧
      (∀ T N, OnePieceInTime L W xs T N width) ∧
      ∀ w, w < width → ¬ OnePieceInTime L W xs 0 (n * cap + (m + 1)) w := by
  dsimp only
  let n := m + 2
  have joined : ∀ T N, OnePieceWithin (perpetualRotation n cap) (Rotation.web cap)
      (Undecided.upto n) T N (cap + 1) := by
    intro T N g inG f inF k room
    let E := T + N + 1
    have lasts : T + N < E * (cap + 1) := by
      rw [Nat.mul_succ]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left E _)
    have window := rotation_one_piece_within n E cap (T + N) lasts g inG f inF (T + k)
      (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc T k _)) (Nat.add_le_add_left room T))
    rw [Nat.zero_add] at window
    apply «所闭之单调» _ _ _ window
    intro x y link
    obtain ⟨listedX, listedY, j, small, fed⟩ := link
    have inside : T + k + j < T + N := Nat.lt_of_lt_of_le (Nat.add_lt_add_left small _)
      (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc T k _)) (Nat.add_le_add_left room T))
    exact ⟨listedX, listedY, j, small,
      (rotation_fedBy_prefix (Nat.lt_of_le_of_lt inside lasts)).mpr fed⟩
  refine ⟨joined, fun T N => (joined T N).inTime (Nat.le_of_eq (Undecided.upto_length n)), ?_⟩
  intro w short onPrefix
  let last := n * cap + (m + 1)
  have ends : last + 1 = n * (cap + 1) := (Nat.mul_succ n cap).symm
  apply (rotation_window_attained m cap).2 w short
  intro g inG f inF t late byEnd
  obtain ⟨s, near, joinedBy⟩ := onPrefix g inG f inF t late byEnd
  refine ⟨s, near, ?_⟩
  match «所闭当且仅当同一或及».mp joinedBy with
  | .inl same => exact «所闭当且仅当同一或及».mpr (.inl same)
  | .inr reach =>
    obtain ⟨_, path⟩ := within_end (R := FeedsBefore (perpetualRotation n cap)
      (Rotation.web cap) (Undecided.upto n)) (fun _ _ step => step.2.2.1) reach
    apply «及之所闭» _ _ («及之单调» _ _ _ path)
    intro x y link
    obtain ⟨⟨listedX, listedY, before, fed⟩, bound⟩ := link
    have inside : x.2 < last := Nat.lt_of_lt_of_le before
      (Nat.le_trans bound (Nat.le_trans byEnd (Nat.le_of_eq (Nat.zero_add last))))
    exact ⟨listedX, listedY, before, (rotation_fedBy_prefix
      (Nat.lt_of_lt_of_le (Nat.succ_lt_succ inside) (Nat.le_of_eq ends))).mp fed⟩

/-- A closed three-place ring is joined within every single step. At step zero its
additional requirements make zero feed two. No window starting later has that link. -/
theorem joined_without_every_link_recurring :
    let L := perpetualRotation 3 0
    let xs := Undecided.upto 3
    ∃ W, L.FedClosed W (fun f => f ∈ xs) ∧
      (∀ T N, OnePieceWithin L W xs T N 1) ∧
      L.FedBy W (2, 0) (0, 0) ∧ ∀ r, ¬ FeedsWithin L W 1 r 0 2 := by
  let W : Web Nat Nat := { Rotation.web 0 with requires := fun t x c => c = x ∨ t = 0 }
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ fed
    obtain ⟨_, _, _, _, present, _⟩ := fed
    exact present
  · intro T N g inG f inF k room
    have within := (rotation_uniform_window_attained 1 0).1 T N g inG f inF k room
    apply «所闭之单调» _ _ _ within
    intro x y edge
    obtain ⟨inX, inY, j, small, same, c, needed, present, gives⟩ := edge
    exact ⟨inX, inY, j, small, same, c, Or.inl needed, present, gives⟩
  · exact ⟨rfl, 1, Or.inr rfl, Undecided.mem_upto (Nat.succ_pos 2), Nat.zero_lt_one⟩
  · intro r edge
    obtain ⟨j, _, _, c, needed, _, gives⟩ := edge
    change c = 2 ∨ 1 + j = 0 at needed
    match needed with
    | .inl own =>
      subst c
      exact Nat.lt_irrefl 0 gives
    | .inr initial =>
      exact Naturals.succ_ne_zero j ((Nat.add_comm j 1).trans initial)

/-! ## Simultaneous feeding attains the reverse bound -/

namespace Pulse

/-- Every formation requires the same condition, which stands at one. -/
def web : Web Nat Unit :=
  ⟨fun _ _ => 1, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => 1, fun _ _ _ => True⟩

/-- All listed members take and give one unit at the last step of each period. -/
def flow (n cap : Nat) : Flow Nat Unit :=
  let amount := fun t (_ : Nat) (_ : Unit) => if Rotation.phase cap t = cap then 1 else 0
  ⟨fun _ => Undecided.upto n, amount, amount⟩

end Pulse

/-- In this balanced flow every pair is joined in time at the period on every stretch.
For any shorter window and distinct endpoints, a stretch long enough to contain the next
pulse and the whole window after it fails the windowed reading. -/
theorem pulse_in_time_not_within_sooner (n cap : Nat) :
    (Pulse.flow n cap).Balances Pulse.web ∧
    (∀ T N, OnePieceInTime (Pulse.flow n cap) Pulse.web (Undecided.upto n) T N (cap + 1)) ∧
    ∀ T N r g f, r < cap + 1 → cap + 1 + r ≤ N → g ≠ f →
      ¬ ReachesWithin (Pulse.flow n cap) Pulse.web (Undecided.upto n) T N r g f := by
  have nextPulse : ∀ a, ∃ j q, j ≤ cap ∧ a + j = (cap + 1) * q + cap := by
    intro a
    obtain ⟨j, ends⟩ := le_dest (Rotation.phase_le cap a)
    refine ⟨j, Rotation.refills cap a, Nat.le_trans (Nat.le_add_left j _) (Nat.le_of_eq ends.symm), ?_⟩
    have clock : a + j = Rotation.refills cap a * (cap + 1) + Rotation.phase cap a + j :=
      congrArg (· + j) (Rotation.clock cap a)
    rw [Nat.mul_comm (Rotation.refills cap a), Nat.add_assoc, ← ends] at clock
    exact clock
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro T N g inG f inF t late _
    obtain ⟨d, ends⟩ := le_dest late
    have endpoint : t = (T + d) + (cap + 1) := ends.trans (Nat.add_right_comm T _ d)
    obtain ⟨j, q, small, pulse⟩ := nextPulse (T + d)
    have fires : Rotation.phase cap (T + d + j) = cap := by
      rw [pulse]
      exact UnifiedDrawdown.cycleRem_mul_add _ _ _ (Nat.lt_succ_self cap)
    rw [endpoint]
    exact ⟨T + d + j, Nat.add_le_add_right (Nat.le_add_right _ j) _,
      «缘在所闭» ⟨inG, inF, Nat.add_lt_add_left (Nat.lt_succ_of_le small) _, rfl, (), trivial, inG,
        show 0 < (if Rotation.phase cap (T + d + j) = cap then 1 else 0) by
          rw [if_pos fires]
          exact Nat.zero_lt_one⟩⟩
  · intro T N r g f short room apart within
    obtain ⟨j, q, small, pulse⟩ := nextPulse T
    have after : T + (j + 1) = (cap + 1) * (q + 1) := by
      rw [← Nat.add_assoc, pulse, Nat.mul_succ, Nat.add_assoc]
    have window := within (j + 1) (Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_succ small) r) room)
    match «所闭当且仅当同一或及».mp window with
    | .inl same => exact apart same
    | .inr path =>
      obtain ⟨_, _, _, i, before, _, _, _, _, gives⟩ := «及之首步» path
      have quiet : Rotation.phase cap (T + (j + 1) + i) ≠ cap := by
        rw [after]
        unfold Rotation.phase
        rw [UnifiedDrawdown.cycleRem_mul_add _ _ _ (Nat.lt_trans before short)]
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le before (Nat.le_of_lt_succ short))
      change 0 < (if Rotation.phase cap (T + (j + 1) + i) = cap then 1 else 0) at gives
      rw [if_neg quiet] at gives
      exact Nat.lt_irrefl _ gives

/-! ## Along a grouping: the window counts the wholes -/

section Wholes

variable {L : Flow F C} {W : Web F C} {members : List F}

/-- **Reaching within every `r` steps passes to the wholes.** Premises: equality of wholes is decided
(asked by `Flow.wholes`); `q` groups formations into wholes; the list `ws` holds the whole of every
formation taking part at any step (`into`) and of every member, whether or not it takes part
(`listed`); `g` reaches `f` within every `r` steps of the stretch. Then the whole of `g` reaches the
whole of `f` within every `r` steps of it in the wholes' own flow (`Flow.wholes`), under any reading
`nd` of a whole's need: a windowed feeding between members is one between their wholes
(`Flow.wholes_fedBy_iff`), and the grouping carries closures (`«保之所闭»`). The windowed counterpart
of `Flow.wholes_withinFeeding` of `Becoming.WholeFlows`. -/
theorem ReachesWithin.wholes {D : Type} [DecidableEq D] {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N r : Nat} {g f : F}
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws) (listed : ∀ f, f ∈ members → q f ∈ ws)
    (within : ReachesWithin L W members T N r g f) :
    ReachesWithin (L.wholes q ws) (W.wholesWith q nd) ws T N r (q g) (q f) :=
  fun k room =>
    «保之所闭» (S := StepIn ws (FeedsWithin (L.wholes q ws) (W.wholesWith q nd) (T + k) r)) q
      (fun x y step => «缘在所闭» ⟨listed x step.1, listed y step.2.1,
        match step.2.2 with
        | ⟨j, below, fed⟩ =>
          ⟨j, below, (Flow.wholes_fedBy_iff (into _)).mpr ⟨y, x, rfl, rfl, fed⟩⟩⟩)
      (within k room)

/-- **One piece within every `r` steps passes to the wholes.** Under the premises of
`ReachesWithin.wholes` on `q`, `ws`, `into` and `listed`, where each listed whole is the whole of a
member (`onto`) and the members are one piece within every `r` steps of the stretch, the listed wholes
are one piece within every `r` steps of it in the wholes' own flow: `ReachesWithin.wholes` at members
naming the two wholes. -/
theorem OnePieceWithin.wholes {D : Type} [DecidableEq D] {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N r : Nat}
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws) (listed : ∀ f, f ∈ members → q f ∈ ws)
    (onto : ∀ d, d ∈ ws → ∃ f, f ∈ members ∧ q f = d)
    (one : OnePieceWithin L W members T N r) :
    OnePieceWithin (L.wholes q ws) (W.wholesWith q nd) ws T N r :=
  fun d inD e inE =>
    match onto d inD, onto e inE with
    | ⟨g, inG, namedG⟩, ⟨f, inF, namedF⟩ =>
      Eq.subst (motive := fun z => ReachesWithin (L.wholes q ws) (W.wholesWith q nd) ws T N r z e)
        namedG
        (Eq.subst (motive := fun z =>
            ReachesWithin (L.wholes q ws) (W.wholesWith q nd) ws T N r (q g) z) namedF
          (ReachesWithin.wholes into listed (one g inG f inF)))

/-- **The window counts the wholes.** Under the premises of `OnePieceWithin.wholes`, with at most
`n + 1` listed wholes, the wholes are one piece in time at window `n · r` in the wholes' own flow:
`OnePieceWithin.wholes` then `OnePieceWithin.inTime` there. The members may be more than `n + 1`. -/
theorem wholes_one_piece_in_time {D : Type} [DecidableEq D] {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N r n : Nat}
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws) (listed : ∀ f, f ∈ members → q f ∈ ws)
    (onto : ∀ d, d ∈ ws → ∃ f, f ∈ members ∧ q f = d)
    (one : OnePieceWithin L W members T N r) (size : ws.length ≤ n + 1) :
    OnePieceInTime (L.wholes q ws) (W.wholesWith q nd) ws T N (n * r) :=
  OnePieceWithin.inTime size (OnePieceWithin.wholes into listed onto one)

end Wholes

/-! ## The join to mutual dependence in time along affecting -/

/-- **One piece in time along feeding gives mutual dependence in time along affecting.** Premises: a
condition a formation requires at one step it requires at every step (`fixed`); the list holds every
formation (`all`); for some one window `w`, on the `w` steps from every step `T` the list is one piece
in time at window `w` (`one`). Then the flow is mutually dependent in time
(`Flow.MutuallyDependentInTime` of `Becoming.ConditionInTime`): from `f` at step `t`, the chain in time
found at step `t + w` starts at a step `s ≥ t`, `f` goes on from `t` to `s`
(`Flow.WithinTime.later`), and each feeding before is an affecting before (`Flow.AffectsBefore`), the
requirement read at the later step by `fixed`. An inclusion of links, passed to closures. The window
is not kept: the target asks only some later step. -/
theorem OnePieceInTime.mutuallyDependentInTime {L : Flow F C} {W : Web F C} {members : List F}
    {w : Nat} (fixed : ∀ t t' f c, W.requires t f c → W.requires t' f c)
    (all : ∀ f, f ∈ members) (one : ∀ T, OnePieceInTime L W members T w w) :
    L.MutuallyDependentInTime W :=
  fun t f g =>
    match one t f (all f) g (all g) (t + w) (Nat.le_refl _) (Nat.le_refl _) with
    | ⟨_, near, closure⟩ =>
      ⟨t + w, WithinClosure.trans
        (Flow.WithinTime.later (WithinClosure.refl (t, f)) (le_of_add_le_add_right w near))
        («保之所闭» (S := L.StepInTime W) (fun a : F × Nat => (a.2, a.1))
          (fun a b step => «缘在所闭» (.inr ⟨step.2.2.1, match step.2.2.2 with
            | ⟨_, c, requires, present, gives⟩ =>
              ⟨c, fixed a.2 b.2 b.1 c requires, present, .inr gives⟩⟩))
          closure)⟩

end Becoming.JoinedInTime
