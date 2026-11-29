# Lane J: independent read

Read, not built; `scratch-final.json` shows every module clean, no axioms.

1. **Eight of the 15 audited theorems restate stock theorems verbatim.**
   - Holding: `held_reading_attains_iff` (L13, which is `cell_policy_iff`) and `reading_gains_iff` (L62).
   - OwnAct: `move_underdetermines` (L15), `act_unselected` (L38) and `common_coarsening_inadequate` (L68).
   - Selection: `through_iff_reads` and `through_iff_reads_by_policy` (L13 and L37, the same statement twice) and `selects_right_iff` (L22).

   Fits, rightly; make them `example`s.

2. **Some of the calls are put in by hand.** In OwnAct L21–28 and L54–59 and Selection L39–44, `fiber_of_uniform` is applied to a constant reading or a two-point fibre. It re-derives what one `trans` or `congrArg` gives. "Calls `fiber_of_uniform`" is true of the proof term, but these are recognition at best (1→9, 8→15, 3→6). Three uses do real work:
   - `through_iff_reads`, as `exactSummary_iff_fibers` at one context;
   - the common act in `common_coarsening_inadequate`;
   - the lower bound in `late_reading_margin_iff`.

3. **`held_reading_gains_iff` (Holding L44–58) says what the report says.**
   - `other` and `reply` enter only as their composite, and any best policy is `p ∘ id`. So "another's reading" adds nothing: the cell form of stock `reading_gains_iff` for a supplied best policy.
   - Everything rests on `best`: the deferred reply must be best at every listed candidate.
   - `choice` is used only for "beats ⇒ fails". The direction "fails ⇒ holding strictly beats every open own rule" needs no choice; split it out.
   - It is a four-line corollary of `cell_policy_iff` and `after_le_after`, so near-definitional.

4. **`common_to_rule_iff_choice` (Inquiry L36–45) is stated as told.** `C` ranges over `Type` only. The forward direction uses `C := R, read := id`, which makes CommonResponse's "a rule … needs choice" exact. It is near-definitional.

5. **`late_reading_margin_iff` (Timed L12–46) is sharp.**
   - It is an exact iff, and the identity rule attains it.
   - Both witness courses are checked in `Course d`.
   - It is open-loop prediction. Its tie to `no_narrower_band` and `lateReturn_band` is by recognition only, as told.

6. **`fixed_margin_iff_bounded` (Timed L50–58) is true as told but near-definitional** (`gap_le_iff` unfolded).
   - Its bound is per course, and nothing joins it to `Course d` or to (5).
   - The contrast for 执中无权 is unstated: for `d > 0`, no constant act keeps a uniform margin on `Course d`.
   - `changing_with_fixed_margin` rightly refutes "a moving target defeats a fixed act".

7. **`inquiry_reply_iff` (Inquiry L52–73) matches.** Choice is used only for ←. Nothing equal was found in `Keeping` or `GuardHorizon`.

8. **The telling has slips.**
   - `factorizing_cert_iff_closed` is listed under Selection, but it is stock and not in the overlay.
   - "None … shortens a proof" conflicts with 5→4.
   - Holding L60 uses `/-`, not `/--`, so it has no docstring.
   - Selection L47–48, "exactly when no act is good", reads as an iff, but it is one witness.

**Verdict:** stands narrower. The withdrawal and the recognition table stand. Keep `common_to_rule_iff_choice`, `inquiry_reply_iff`, `late_reading_margin_iff`, `fixed_margin_iff_bounded` and its witness, and `held_reading_gains_iff`. Tell the last as "a supplied best policy" and split out its choice-free direction. Make the eight restatements examples, and tell the contrived calls as recognition.
