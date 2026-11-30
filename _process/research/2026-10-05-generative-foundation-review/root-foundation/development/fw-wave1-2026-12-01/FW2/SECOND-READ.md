## Second reader's report: row FW2, `Becoming.CascadeError`

I compared the Lean with the module docstrings, the implementer's report, board row FW2 and Candidate 1 in `tmp/frontier-2026-12-01/w-judging-together.md`. I also checked it against the landed `JudgingTogether`, `Typicality`, `Cascade` and `ReachedCascade`.

I ran no build, as the brief asks; the green build is the implementer's. The only thing I ran was a short Python enumeration of the hearing rule to check numbers, reported under F6. That enumeration matches `three_five_eleven`: 7 = 7 at three members and 55 against 51 at five, at weights (2,1).

**Verdict:** No finding is *must fix*. Every main theorem proves what its docstring says, the premises can be met and none is vacuous, and the walls are correct. I found three prose overstatements (*should fix*), one missing wall (*should fix*) and a few notes.

### 1. Main theorems against their docstrings

- **Carrier.** `weight q p` gives a wrong reading (`true`) weight `q`, the same carrier and the same `maj` as `JudgingTogether.jury_share` (JudgingTogether.lean:277, 281). `actsOf` (l.87) reads `Typicality.courses` in its latest-first order, and `actsOf_turns` (l.897) ties it to `Turns.acts`. So (e) really is a contrast on the same readings and weights.
- **(b) The masses.**
  - `expect_succ` (l.274) and `expect_pairs` (l.313) are sound.
  - `wrong_closed`, `right_closed`, `cascade_ratio` and `masses_whole` (l.351–420) match the candidate's (b) exactly.
  - `cascade_masses` (l.428) states the three shares.
- **(c) The majority heard in turn.**
  - `heard_share` (l.466) is right. One more pull from the pair standings gives `(p+q)·W_m + q·(2pq)^m`.
  - `heard_closed` (l.485) is algebraically the candidate's (c).
  - The reading `L + r^m·(q/(p+q) − L)` in the docstring is labelled "Read as shares" and agrees with it.
- **(d) The floor.**
  - `heard_floor` (l.520) needs `0 < q < p` and is strict at every `m`.
  - `heard_tends` (l.533): the natural-number subtraction is exact under `q < p`, by `heard_excess`. `M·(...) < (p²+q²)·(p+q)^(2m+1)` is exactly "share − L < 1/M".
  - `heard_below_one` (l.562) states the share is below `q/(p+q)` at `2(m+1)+1 ≥ 3` members. That is the candidate's "m ≥ 1".
- **(e) The contrast and the conjecture.**
  - `heard_vs_counted` (l.606) is `jury_vanishes` at `M = p²+q²` weakened by `q² ≥ 1`, together with `heard_floor`. It is correct.
  - `heard_ge_counted` (l.669) is exactly the reader's conjecture, `E_c(m) ≥ errorMass p q m` for `q ≤ p`. The calc chain (`jury_step`, then the induction hypothesis, then `heard_step`, then `small` through `binom_middle`) is valid.
- **(a) The cascade.**
  - `locked_wrong` and `locked_right` (l.778, 793) take a `k` whose premise `cascadeWrong ((hearing r).acts w k) = true` depends on the world and can be met (`start_depends_on_world` meets it at k = 2). Their third conjunct is literally `Turns.acts_alike_along ∘ Turns.lawAlikeAlong_of_along`, so they are real cases of `ReachedCascade`.
  - `own_before_lead` (l.861) is correct.
  - `hearing_reads_own` (l.734) holds for every `r` and `W`. Its witness is the history `[]`, which no run reaches for k ≥ 1; that is enough against `ReadsOnlyActsFrom`, and `no_fixed_member` covers the reached histories.
  - In `start_depends_on_world` (l.871), `Law.memberAt` lists the first member first (Prelude.lean:756). The three claims are as described, with members numbered from 0. Because the wrong lead persists, being false at 3 means it is false earlier too, so member 4 really is the first.

### 2. "Case of" and "reproves" claims

- **"`locked_wrong` and `locked_right` are cases of `ReadsOnlyActsAlong`, `lawAlikeAlong_of_along` and `acts_alike_along` at a world-dependent `k`".** These are literal cases.
- **"This is the world-dependent starting position that `ReachedCascade` lists as not derived" (header l.23–24; report §1(a)).** This holds only partly.
  - `ReachedCascade`'s "What is not derived" names a general item: "a position `k` that depends on the world (a stopping time)", for any `Turns`.
  - What is proved is one rule at a parameter `k` whose premise is world-dependent. No stopping time τ : W → ℕ is defined, and no general law is stated.
  - So this is a case of the item, not the item derived. → **F3**.
- **"`heard_share` sits on `jury_share`'s exact carrier."** This is true.
- **"`heard_step` is the counterpart of `jury_step`."** This is true: `p·q·(p−q)·(2pq)^m = 2^m·(pq)^(m+1)·(p−q)` stands in place of `binom(2m+1,m)·(pq)^(m+1)·(p−q)`.

### 3. Walls

`floor_walls` (l.709):
- **(1,1), five members.** It meets `0 < q`, fails only `q < p`, and gives equality, so strictness fails. Correct.
- **`heardError 2 0 3 = 0`.** It meets `q < p`, fails only `0 < q`, and the conclusion becomes `0 < 0`. Correct.
- **(2,1), m = 0.** It meets `0 < q < p`, fails only "at least three members", and gives equality. Correct.
- **`heard_fair` (l.527).** This is the general form of the first wall. Correct.

`no_fixed_member` and `hearing_reads_own` are correct as stated. On the carrier of `no_fixed_member`, see F2.

The missing wall is in F4.

### 4. Ring direction

The module imports `Becoming.JudgingTogether` and `Becoming.ReachedCascade`, and neither is in `INSTANCES` or `APPLICATIONS` (check_becoming.py:140–141). I also walked the full transitive import closure (122 modules) and none of them is on either list. `SupportGated.sub_pos_of_lt` comes from Prelude.lean:652. **Clean.**

### 5. Findings

**F1 (should fix). "Members who hear one another's readings (that is (e))" in the header, l.53.**
- (e) is the majority of each member's own reading, counted. Nobody hears anybody. This is the same slip the implementer rightly flags in the candidate's title ("reasons heard").
- Corrected sentence: "**Where it fails:** members whose own readings are counted rather than their acts heard in turn (that is (e)); …"

**F2 (should fix). `no_fixed_member` is claimed for the hearing rule in general, but proved on one carrier.**
- Quoted:
  - header l.18–19: "for no fixed member does `ReachedCascade`'s premise at the histories reached hold at every world (`no_fixed_member`), so `Turns.cascade_through_along` does not apply either";
  - docstring l.842–843: "`Turns.cascade_through_along` does not apply to the hearing rule";
  - report §1(a): "So `Turns.cascade_through_along` never applies either";
  - report §6: "which proves `ReachedCascade`'s own remark about natural choosers for this rule".
- The theorem (l.844) is stated only for `W = Nat → Bool` with `r n w = w n`, so every reading sequence is a world.
- For other couplings the general sentence is false. Take constant readings `r n w = true`: then `∀ w, ReadsOnlyActsAlong 2 w` holds and `cascade_through_along` applies. That is the "scripted prefix" exception in `ReachedCascade`'s own remark.
- Corrected header: "and where the worlds give every sequence of readings (`W = Nat → Bool`, `r n w = w n`), for no fixed member does `ReachedCascade`'s premise at the histories reached hold at every world (`no_fixed_member`), so `Turns.cascade_through_along` does not apply there."
- The same qualifier ("on the worlds of all reading sequences") belongs in the docstring at l.842 and in report §1(a) and §6.

**F3 (should fix). "This is the world-dependent position that `ReachedCascade` lists as not derived" (header l.23–24; report §1(a)).**
- Corrected sentence: "This gives, for the hearing rule, a case of the world-dependent position `ReachedCascade` lists as not derived: the premise holds from the member at which `w`'s lead reaches two."
- The header at l.19–20, "At each world it holds from the first member at which the lead is two", also needs a qualifier. Some worlds never reach a lead of two: the level mass `(2pq)^m` is positive, as the implementer notes. Corrected: "At each world whose lead reaches two, it holds from that member on."

**F4 (should fix; brief item 3). `heard_ge_counted` has no wall for its premise `q ≤ p`.**
- My enumeration of the rule (Python, not Lean) gives `heardError 1 2 2 = 188` against `errorMass 1 2 2 = 192`, and 1724 against 1808 at m = 3.
- So when a single reading is worse than chance, hearing in turn errs *less* than counting readings, and the premise does work.
- Suggested wall, by `decide` like `three_five_eleven`: `heardError 1 2 2 = 188 ∧ JudgingTogether.errorMass 1 2 2 = 192`.
- At three members (m = 1) the two coincide (20 = 20) at every weight, so a wall needs at least five members.

**F5 (should fix). "The first two acts fix the course until a reading is heard as a reason" (Readings, l.50).**
- The course is fixed once the lead reaches two, which need not happen after the first two acts. In `start_depends_on_world`'s second world it happens only after four.
- Corrected sentence: "the first lead of two acts fixes the course until a reading is heard as a reason."

**F6 (note). "Ties are broken to the member's own reading" (header l.11–12, report "Setting").**
- In the rule (`follow`, l.75), a lead of one goes to the member's own reading. "Tie" means the Bayesian indifference, not a tie in the counts, so a reader can take "ties" to mean a level count.
- Suggested sentence: "where the lead is under two, including a lead of one (where the Bayesian member is indifferent), it acts on its own reading."

**F7 (note). "Falls to `L`" (header l.35; `heard_tends` docstring l.531).**
- What is proved is "tends to" (for every `M`, eventually within `1/M`). That the share decreases step by step is true (r < 1 and the coefficient is positive), but no theorem proves it.
- Use "tends to `L`", or add a monotonicity lemma: it follows from `heard_step` and `heard_excess`.

**F8 (note). "After `2*m` members the acts are level or in a cascade" (header l.26; `expect_pairs` docstring l.310).**
- The Lean shows this only as a weighing (`expect_pairs` for every `g`).
- The plain combinatorial fact, that a list of acts of even length never stands at `wrongByOne` or `rightByOne`, is not stated. With positive weights it follows. As worded it reads as a fact about every course, which is true but not itself proved.

**F9 (note). Board row FW2.**
- Its claims match the Lean: floor "at least" for every m when 0 < q < p (proved strictly), tends to it, and counting own readings vanishes.
- "The cascade begins at a world-dependent member" needs F3's qualifier: in some worlds it never begins.

**F10 (note). The implementer's §6 corrections are right.**
- The candidate's title "reasons heard let it vanish" is wrong, as the implementer says.
- The conjecture is proved in its non-strict form.
- The module is a separate leaf, not an extension of `JudgingTogether.lean`.

**Counts.** 53 theorems and 75 declarations (counting `def`, `inductive` and `theorem`) match the report.

### 6. Missed simpler statement or join (optional)

A general stopping-time law in `Turns` (or `ReachedCascade`) would turn `ReachedCascade`'s general not-derived item into a theorem, with `locked_wrong` and `locked_right` as its cases. Sketch:
- Take τ : W → ℕ with `ReadsOnlyActsAlong (τ w) w` at every w.
- Assume τ is a stopping time: `AlikeBefore (τ w) w w' → τ w' = τ w`.
- Conclude that every selection through the acts is a selection through the couplings before τ.

The one-world form is just `acts_alike_along` at k = τ w. The selection form is the real join.

A strict form of `heard_ge_counted` for m ≥ 2 is also within reach, since `2^m < binom(2m+1, m)` for m ≥ 2. The implementer lists it as not attempted.

### Files read

- `/Users/ren/theories/tmp/frontier-wave1-1201/FW2/Becoming/CascadeError.lean`
- `/Users/ren/theories/tmp/frontier-wave1-1201/FW2/REPORT.md`
- `/Users/ren/theories/_process/board/rows/FW2.md`
- `/Users/ren/theories/tmp/frontier-2026-12-01/w-judging-together.md` (Candidate 1, l.199–256)
- From `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/`:
  - `Becoming/JudgingTogether.lean`
  - `Becoming/Typicality.lean`
  - `Becoming/Cascade.lean`
  - `Becoming/ReachedCascade.lean`
  - `Becoming/Prelude.lean`
  - `check_becoming.py`