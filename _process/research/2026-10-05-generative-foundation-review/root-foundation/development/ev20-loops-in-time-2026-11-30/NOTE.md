# EV20: what lasts closes loops of feeding in time

*30 November 2026, row EV20 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "Please keep pushing the frontier." ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-keep-pushing-the-frontier.md)). AI-written.*

## The question

EV18 (`Becoming.WhatLasts`, on main) proved that a list closed under feeding whose members each consume beyond their starting stocks is fed from within through a loop of feeding, plural where none gives back what it takes. That loop collapses time: its links may be witnessed at any steps, in any order. Chapter 04's Open asked how parts first come to live as one, when the feeding links form a loop in time.

## What is proved

- **A finite line in time returns** (`FiniteCycles.returns_in_time`, with `PredecessorsWithin` and `trace_back`). This holds for any relation on members at steps. Suppose every listed member, at every step from `T + w` through `T + N`, has a listed predecessor at one of the `w` steps before. Then every member at a step `t` from `T + length · w` is reached from the end of a loop that returns to one member at a later step, starting at most `length · w` steps before `t`. The proof traces predecessors back and applies `revisits_within`; the reaches come from «线则及» and «线则所闭». No decidable equality is used.
- **What lasts closes loops of feeding in time** (`WhatLasts.fed_within_window`, `lasting_composition_loops_in_time`, `loop_in_time_within`, `lasting_composition_plural_loops_in_time`). A member *feeds another before* a step (`FeedsBefore`) when it gives, at an earlier step, to a condition the other requires there. A *loop in time* (`LoopInTime`) is a chain of such links at strictly increasing steps, from a member back to it; with time collapsed it is a loop of feeding (`feedsBefore_reach`). The premise is that no consumed condition falls by `w` across any `w` steps of the stretch. Under it, each member is fed from within at one of every `w` steps, and a loop in time closes within the first `length · w` steps and in every later window of that length. Where no member gives to its own consumed condition, every link joins distinct formations.
- **The capacity case** (`keeps_of_capped`, `loop_in_time_within_capacity`). A condition holding at most `cap` cannot fall by `cap + 1`, so `w = cap + 1`. The steady pair closes a loop in time within every four steps (`steady_pair_loops_in_time`).
- **Exactness and the work the capacity does** (`ExchangeOnce`, `exchange_once_without_loop_in_time`). Two formations each give `gift` once, at step `stock`, to the other's condition. They meet every premise for `stock + gift` steps and have no loop in time, though with time collapsed they feed each other. At `stock = cap` and `gift = cap + 1` they last `2 · cap + 1` steps, one short of the bound `2 · (cap + 1)`, so the bound is attained at two members. From empty conditions they last `gift` steps, so without a capacity no bound in the members and their starting stocks holds.

## Checks

- Scratch builds: `Becoming.FiniteCycles` has 8 theorems and 12 declarations; `Becoming.WhatLasts` has 50 theorems and 63 declarations. All have empty axiom lists.
- The environment audit of both modules' generated constants admits only `DrawGate.mk.injEq` on `propext`, which was there before.
- `research.py check` and `research.py links` are clean for this row, except for the receipt bindings and the record page, which the train writes.
- The full suite and the gate are left to the integrator's train.

## The independent read and what changed

A first Fable read, on the first version, found the Lean sound and the exactness right. It found the telling wider than the Lean in several places. "Passed on" implied tracked units, so the edge is now `FeedsBefore` and its telling says what is and is not asked. A loop's last step `s'` asserts nothing of the member at `s'`.

It also found:
- The capacity was stronger than the proof uses. The theorems now take the window premise, and the capacity form is a one-line case.
- `traced_reach` duplicated the grammar's line laws. It is gone; the proof calls «线则及» and «线则所闭».
- The two-member example's starting stock grew with its capacity. It now has a free starting stock, so it also shows that no bound in members and starting stocks holds.
- `Frequency.RoundTrip`, a return around couplings in time order, needed a pointer; the section header now says how the two differ.

Not adopted:
- Making every node a giving event. It would cost the exactness by one step.
- A fold of the untimed finite cycle law into the timed one. It saves no lines; the module header says it follows at `w = 1` (argued, not compiled).

## Left

- Whether draining and renewing exhaust the courses at a horizon.
- How a loop in time, once closed, keeps the capacity it lives within.
- Loops of compositions: a whole formed by a loop in time is itself a member of a larger one. This is the step across scales.
- Exactness for more than two members.
