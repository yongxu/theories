# Lane S, round 2: independent read

I read the overlay, the fits and the stock they call; no builds.

1. **`WidensByKeeping` is the lexicographic order, near-definitional** (`WideningOrder.lean:24–37`). It is `(S ∧ P) ∨ (P ∧ ¬P⁻¹)`, with `P = StopsBelow` and `S` = eventual widening: classically "status first, then eventual widening". So "a separate lexicographic construction was withdrawn" should say that this order *is* the lexicographic order. It is not a re-packing (`StopsBelow` is new). It is a fresh `strictJoin` instance, like `TailOrder`, and uses only eventual widening's order laws. What checks:
   - It is a strict partial order on all level paths, for any web and `R`.
   - `_of_keeps` (l.49) ranks every keeper above every nonkeeper.
   - `_iff_of_same` (l.41) is an exact iff at `¬K l ↔ ¬K m`, which covers both keeping and both stopping.

2. **`no_order_on_all_courses` restates a reading the stock already gives** (`WideningOrderCases.lean:82`). The witness meets every premise: `full` is in the family, it eventually widens `rising`, it stops, and `rising` keeps widening. But the stock already says "No order ranking every course that keeps widening above every course that does not agrees with widening" (core `EventualWideningInstances.lean:34`, `not_monotone`). This theorem turns that sentence into a theorem for eventual widening. Tell it so. Also say plainly that `WidensByKeeping` ranks `rising` above `full`, although `full` widens `rising` at every step.

3. **The lag-pair verdict matches a stock order** (l.42). The witness is correct, but the stock's `TailOrder` (strict, containing eventual widening) already ranks lagging above travelling (core `ComparingCourses.lean:1474`). Say that the new order agrees with it.

4. **`ranksWideningOnTail_iff` and `_no_reverse` are exact** (l.66, l.82). "Possible" quantifies over every relation on a supplied family's index type. The requirement is to contain, or not reverse, every eventual widening, *across* statuses. Targets (i)–(iii) alone always hold (item 1). The boundary is sharp but shallow: the forward direction is a two-step cycle.

5. **The record results are proved as told** (`WideningRecord.lean:70`). `widening_neither` holds on all level sequences, given one keeper and one stopper. Its proof term uses `verifiable_iff_verified` and `not_refutable_of_adheres`. It is not the stock's insulation result, which concerns a fixed comparator (core l.124, l.133). Still, `eventually_neither` and `widening_neither` are cases of one unstated law: a tail-invariant reading with a member and a non-member is neither. No theorem instantiates the premises, though `OwnCondition.web` meets them. "Mixed pair" collides with `Web.Mixed`.

6. **The fit counts are right, but the bounded fit adds lines.** By proof lines, the dense fits save 4 and add 3, plus a statement and a new module. `not_listed_includes_keeping` saves 2 and adds 9. After the fit, `Web.splice`, `splice_before` and `splice_from` go unused (fit `EventualWideningInstances.lean:95–105`). Retiring them would complete the compression. The count of 15 new theorems is correct.

Verdict: stands narrower: tell `WidensByKeeping` as the near-definitional lexicographic order, which reverses widening at saturation. Tell `no_order_on_all_courses` as the stock's saturation reading made a theorem, and the lag-pair verdict as agreeing with `TailOrder`. Join `widening_neither` and `eventually_neither` as cases of one tail law, and retire the unused splice lemmas.
