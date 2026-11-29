# Evaluation is with respect to something

29 November 2026, Claude chat in the theories project. Ren's messages are verbatim.

A session, taking an independent reader's corrections, had written: "The Chinese edition already says "本论没有一条定理作评价" (“no theorem of the account evaluates”), which matches the reader's suggested wording exactly. Applying all the fixes:". Ren quoted it and wrote:

> somehow suspicious
> i think evaluation, and how evaluation works, should also be on the map right?

The Chinese line had been carried from the English in the 律 → 定理 rename, so the match was one sentence in two languages, not a second reading. Told that the map already holds how evaluation forms (07 §1), what a selection reaches and where it locks (07 §3.5, §6), and offered a wording that kept the evaluative standard as a hypothesis a theorem takes, Ren replied:

> I still don't quite like your way of framing because evaluation is always with respect to something. And with respect to that thing itself, the mode of the thing that's been constructed, and what kind of relationships that can create that with respect to, and make sure that is legitimate, is definitely also on the map.

Asked whether to reword the line where it stands and to claim a row for legitimacy as a relation the map proves, Ren replied:

> Yes, do both

Context. What the Lean shows is narrower than "no theorem evaluates": a statement reading only the dynamics entails no significance (`ReadsOnlyDynamics.not_entails`), and ranking theorems rank under an order they name (`Web.extension_ranked_of_increasingInOwn`, `Weighting.widens_iff_every_positive`). Legitimacy entered until now only as the supplied premise J4. The rewording is in [07 §1](../../theories/becoming/chapters/07-SIGNIFICANCE.md#with-respect-to); the row is LG on [the board](../../_process/BECOMING-WORKBOARD.md).

After the sweep and stages 2 and 3, with the stage-3 leaf module named `Becoming.Legitimacy`, Ren wrote:

> Legitimacy is a bad name - soundness is much better

The module was renamed `Becoming.Soundness`. Its central notion is a standard sound for what it is for, through what it reads (`SoundFor`); it does not define legitimacy, which stays the row's question and the supplied premise J4.
