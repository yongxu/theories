I applied every must-fix and should-fix item the brief sent to me (S2–S5), plus N3 and N2. The final compile is clean: `unclean` is empty and `with_axioms` is `{}`. It took 4 Lean runs of the cap of 25, and none were held.

I edited only `/Users/ren/theories/tmp/frontier-wave1-1201/FW1/Becoming/RingTurns.lean`. No theorem was renamed. Two walls now carry their premises in their statements, which makes them stronger.

## Findings and what I did

- **M1, M2 (board row text):** these are for you in the record. The module's own prose now matches both corrections:
  - It says the return map reverses the order where the loop is odd, and that the level comes back as its reflection only in reflecting rings.
  - It never claimed the `Withholding` or Yijing cases.
- **S1, S6 (implementer's report):** not mine to change. They are listed below.
- **S2, fixed in prose:**
  - The title is now "A ring answers itself through its loop: the sign of a loop bounds its return".
  - The first paragraph adds that the return map reverses the order where the loop is odd, and that the level comes back as its reflection only in reflecting rings.
- **S3, fixed in prose:** I used the reader's wording: the result "agrees with the rule for Boolean automata circuits as the reader recalled it (Demongeot, Noual and Sené 2012; not checked here)".
- **S4, fixed in prose:**
  - The module bullet now reads "One link is the old law, by specialisation". It names both `one_link_reversing` and `one_link_keeping`, and ends "The ring laws are proved through these two laws, so this recovers them and retires no proof."
  - The docstrings of `one_link_reversing` and `one_link_keeping` say the same.
- **S5, fixed in Lean:**
  - `Reflects.link : Reflects hi g b → Link hi g b` is added. It needs a helper, `sub_le_sub_left'`: core's `Nat.sub_le_sub_left` brought in `propext` through my first version of the proof, so the helper is proved by induction instead.
  - `shift_meets m` proves that the untwisted ring meets `even_returns`' premises: its links are `Link 1 (same c) false`, its start is within the band, and its parity is even.
  - `twisted_meets m` proves that the twisted ring meets `odd_returns`' premises. It therefore meets all of `even_returns`' premises except parity, so `twisted_exact` is now a parity wall checked against those premises.
  - The docstrings of `shift_exact` and `twisted_exact` cite these.
  - **`wall_neither` (stronger):** its statement now opens with a conjunction. The link keeps the band up to 3 (`ThreeCycle.keeps`), it is neither `Link 3 _ false` nor `Link 3 _ true` (`ThreeCycle.neither`), and the start satisfies `1 ≤ 3`. The old two conclusions follow.
  - **`wall_rest_of_odd_loop` (stronger):** its statement is now `(Reflects 2 (2 − ·) true ∧ Link 2 (2 − ·) true ∧ odd loop ∧ 1 ≤ 2 ∧ odd 2 = false) ∧ ∀ t, … = 1`. The old recursive statement moved to the new `rest_of_reflection`.
- **N3, taken:** `ring_rest_iff f x i j t` states that condition `i` is had again one circuit later if and only if its level is a rest of the return map: x_i(t+k) = x_i(t) ↔ G_i(x_i(t)) = x_i(t). This is the "exactly where a rest" half of conclusion 3. The first paragraph cites it.
- **N2, cheap version only:** I left `flips` and `odd` as they are and added `flips_xor : flips a b = Bool.xor a b`. In this toolchain, `xor` lives in the `Bool` namespace.
- **N1, N4–N7:** nothing to do in the module. The module never mentions 亢則害 or "sharp".

**New names:** `flips_xor`, `ring_rest_iff`, `sub_le_sub_left'`, `Reflects.link`, `none_even`, `shift_meets`, `twist_odd`, `twisted_meets`, `rest_of_reflection`. `none_even` and `twist_odd` were pulled out of `shift_exact` and `twisted_exact`.

## Last build

```
"unclean": [],
"Becoming.RingTurns": { "theorems": 49, "declarations": 65, "with_axioms": {} }
```

That build was run 4 of 4:
- run 1 failed on the unknown name `_root_.xor`;
- run 2 had `propext` coming in through `Reflects.link`;
- run 3 was clean;
- run 4 was clean again after the docstring-only edit.

Only focused builds of this module ran; no wider suite was run.

## Sentences in the record that are now wrong

**`REPORT.md`:**
- **l.1:** "as written" is S1, and "4 of the 60 Lean runs" is S6. Use the reader's corrected sentences.
- **l.3 and l.76:** the counts "40 theorems in 56 declarations" are now 49 and 65.
- **l.43, l.62:** the heading "One link is the old law" and "Made cases … by restatement" should say "by specialisation; no proof retired".
- **l.66:** `wall_neither` now also states that its link keeps the band and is of neither sign.
- **l.68:** `wall_rest_of_odd_loop` now states its premises, and its old content is `.2` (or `rest_of_reflection`).
- **l.54, l.84:** they still hold. They could also cite `ring_rest_iff` as the exact-rest statement.
- **Possibly missing:** the report may not cite `Reflects.link`, `shift_meets` or `twisted_meets` as program checks on the attainment witnesses. They should be added.

**Board row `_process/board/rows/FW1.md`:**
- The title "a ring answers itself reversed: the sign of a loop decides its return" no longer matches the module title.
- "with the pattern returning reversed after one circuit" is M1.
- "It would make … its one-link cases and `Withholding.Ring` … its untwisted case; the Yijing … is its twisted ring of six" is M2, and the one-link part should also say "by specialisation".