# The WhatLasts part of row WAY2, offered to row EV (board rule 2)

AI-written, 30 November 2026.

Row WAY2 built, in `Becoming.WhatLasts`, a list form of the stock bound and kind forms of the feeder and loop laws for any map `kind : F → K`. The same afternoon row EV21 (tip `89a9397c89`, in train TR-30D) added to the same module the in-time laws over a grouping `q : F → D`, and `wholes_plural_loops_in_time` takes the same premise as the kind law (no member gives, on the stretch, to the consumed condition of a member of its own whole). WAY2's `kind` is EV21's grouping `q`, with time collapsed. Two sessions should not land the same notion twice in one file, so this part is withdrawn from WAY2's payload and given here to the owner of row EV, who decides whether to merge, cite or drop it.

**What is here**
- `WhatLasts.diff`: the edit against main `f19d88f2b4` (before EV21). It applies to that file; after TR-30D it needs placing by hand. The compiled file is kept, git-ignored, at `tmp/way-kinds-2026-11-30/Becoming/WhatLasts.lean`.
- `what-lasts-is-fed-from-within-through-a-loop.additions.json`: record sentences for these laws, already corrected after an independent read.
- `HOME-04-LIFE-draft.txt`: a home paragraph.
- `../NOTE.md` and `../READ.md` cover this part too (seven Lean runs, scratch build clean, axiom reports empty; the independent read and what it changed).

**What the diff holds**
- `list_stock_bound`: a closed list in which a member requires a balanced condition through n steps of positive uptake, no member giving to it, has `level (T + n) c + n ≤ level T c`; `singleton_stock_bound` becomes a call, statement unchanged. This one has no counterpart in EV21 that was found.
- `GivenFromWithin.other_kind_feeder`, `members_fed_by_other_kinds`, `lasting_composition_kinds_loop`, `kinds_feeding_loop_has_two_kinds`: for any `kind`; `GivenFromWithin.other_feeder`, `members_fed_by_others`, `distinct_feeding_loop_has_two_members` become their `kind := id` calls, statements unchanged.
- `lasting_composition_two_needs` (at `kind := need`) and the witness `Trio.fed_across_kinds` (two formations consuming one condition, both fed by a third consuming another).

**How it stands against EV21's laws**
- Same premise on kinds, as said. Different premise on consumption: these laws sit in the `Lasting` section, with per-member stretches and `beyond` (each member's stretch is longer than its condition's starting level); EV21's `Window` section takes one length `N` and `keeps` (no consumed condition falls by `w` across `w` steps). Neither set of premises was shown to give the other.
- These are time-collapsed (a loop of the relation); EV21's keep time and bound the loop by `wholes.length * w`.
- The independent reader's assessment applies: the kind laws are a reading of `members_given_from_within` (the giver it finds gives a positive amount, so lies outside any kind barred from giving); the plurality is in the premise.
