# Row WAY2: what the payload holds and what the train owes

AI-written, 30 November 2026. Second form of the payload: the `Becoming.WhatLasts` part was withdrawn and offered to row EV (see `offered-to-row-ev/README.md`), since row EV21 landed the same notion in that file with time kept. What lands here is the `Becoming.Wholes` part only.

**In the payload**
- `Becoming/Wholes.lean`, edited in place (no new module, no new import). New declarations: `Becoming.Web.{counts_le_of_sublist, counts_add_not, AllWhole.active_of_more_parts, AtLeastWhole.active_of_sublist, AtLeastWhole.active_iff_inactive}`, `Becoming.Rafters.{tolerance, more_parts}`. No existing statement changed.
- This folder: `NOTE.md` (the implementer's report, both rounds, both modules), `READ.md` (the independent read and what was done), `drafts/` (additions to record `a-whole-of-every-part`; one home paragraph), `offered-to-row-ev/` (the withdrawn `WhatLasts` part: diff, record sentences, home paragraph, and how it stands against EV21's laws).
- `sources/15-codex-theory-conversations/2026-11-30-theway-read-against-the-ledger.md`: Ren's words of the session.

**Checked before hand-over** (focused only; no core run, no gate, no render)
- `scratch_build.py` on the overlay, run 7: `Becoming.Wholes` 105 theorems and 137 declarations, `unclean []`, `with_axioms {}`. It was compiled in one run with the overlay's `Becoming.WhatLasts`, which `Wholes` does not import. The modules importing `Wholes` rebuilt clean on run 3, before the fix round renamed the two counting lemmas (used only inside `Wholes.lean`).
- Not run: the checker's environment audit of generated constants, proof uses, the record's scoped check, the gate.

**Owed by the train**
1. Core run for `Becoming.Wholes` and what imports it; then `proof_uses.py`.
2. Record `a-whole-of-every-part`, from `drafts/a-whole-of-every-part.additions.json`: append `append_laws` to `laws` (to 10) and `append_does_not_show` to `does_not_show` (to 4), append `history`, leave `statement` as it is (at its cap); re-point the binding.
3. Home, from `drafts/HOME-02-MAP-draft.txt`: one paragraph in `chapters/02-MAP.md` after the paragraph the draft names.
4. The counted figures on the fronts and one render.

**After it lands** (row WAY2's own): re-read line 138 of pass `r-way-theway` against the record; lines 23, 25 and 33 wait on what row EV does with the offered part.
