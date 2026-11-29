# WT L5 · Reader on `Becoming.TwoCycles`

*29 November 2026. Independent reader (Claude), read only; no Lean run. AI-written.*

**Verdict: sign with fixes.** The three laws say what the card means, and the four cases go through the laws. The fixes are three docstring citations and one unused import. A rule-9 fold is still owed.

## 1. The law

- `phases_meet_iff` (TwoCycles.lean:303–310) is claim 1 exactly. Its premises can all hold. It is not true by definition: the reverse direction needs Euclid (`balanced_gcd`, :157–181).
- `unique_hit_in_lcm_window` (:356–387) is claim 2 for every start `T`. `hit` is the "where it exists" clause.
- `first_joint_return` (:338–352) is claim 3 at step 0.
- `same_phases_iff_same_mod_lcm` (:313–335) is extra: two steps have the same pair exactly when they agree modulo the lcm. This is the distinguishability across windows that §E.1 calls missing (reads/unopened.md:80).
- I found no hidden strengthening or weakening.
- One fragility, not a fix: `gcd_equation` (:50–58) unfolds Init internals (`Nat.gcd._unary`, `WellFounded.Nat.fix.go`, `eager`; :25–48). A toolchain bump may break it.

## 2. The join

- `two_three_hit_from` (:434–442) has the kernel theorem's signature (Kernel/FiniteCounting.lean:233–234). Its proof uses `phases_meet_iff` at gcd 1 (:439) and the window theorem at lcm 6 (:441). The old statement is therefore a genuine corollary. The join is by derivation, not by a call, as the note says.
- **No term calls any FiniteCounting theorem.** Those names appear only in docstrings (:15, :432). The import (:1) gives nothing beyond Prelude and CoreHelpers. As it stands, the module lands *beside* the kernel with a second proof, which rule 9 forbids.
- **Fix 1:** change :1 to `import Becoming.CoreHelpers` and run one scratch build. Without it, the kernel cannot import the law without a cycle.
- **Fold owed (coordinator):** FiniteCounting imports the law, or the law moves into the kernel.
  - Prove `coprime_phase_hits_overlap_from` as `two_three_hit_from`, and `coprime_phase_hits_overlap` (:191) as its T = 0 case.
  - Retire the case split and the `add_six_*`/`mul_six_*` helpers (:191–282). I found no use of them outside the file.

## 3. The cases

- The 260/365 cases (:392, :400) derive from the law. They match §E.1 at its level: indices counted from a common origin, each count read as a single period.
- The 10/12 cases (:410, :419) are correct for Jia-Zi = (0,0).
- **The 干支 case has no reading.** A search of `reads/` finds no stem-branch passage; only the card adds it (lanes/L5.md:3). Nobody checked the HKO table, and I did not open it. **Fix 2:** say this in the docstring (:12–13), or file a reading line.
- `sixty_of_120_pairs_agree_in_parity` (:426) counts pairs that pass the parity test, not pairs that occur. "60 of 120" needs :419 as well, and the docstring says what it proves.

## 4. The wall

`skipping_one_tick_breaks_six_step_return` (:451) is right. The readings are 0, 2, 3, 4, 5, 6, 7. Step 5 repeats (0,0), and step 6 gives 7 % 2 = 1, so both halves of claim 3 break.

- The witness meets the other premises: the periods are positive and the phases are 0.
- The dropped premise, one tick per step, is fixed by the model (:4); no theorem takes it as a hypothesis. That is acceptable for a recognition wall.
- The same witness also breaks claim 2: (1,1) is absent from steps 0–5. This could be stated.

## 5. The telling

- **Fix 3a (:389–391):** the stela records one paired date, not the 18,980-day return. Write it as the note does: NMAI pp. 8–10 gives the periods and the return.
- **Fix 3b (:398–399):** cite §E.1 for the claim that the phases never meet, and NMAI only for the periods.
- **Fix 3c (:449–450):** "the counterexample proposed in reading §E.1" goes too far. The reading only says a skipped day "calls for a different clock model" (unopened.md:78). Say "named as outside the model."
- The other docstrings, the note's call line (:441) and its count of 11 public theorems are right.

## 6. Names

The names fit what is proved, and none is named after a tradition. `phases_meet_iff_agree_mod_gcd` would be more explicit; this is optional.

## Second read

*30 November 2026. Same reader, read only; no Lean run. AI-written.*

**Verdict: sign.** Every fix is met in the revised module (`lean/all` and `lean/L5` copies identical).

- **Fix 1:** met. The only import is now `Becoming.CoreHelpers` (:1). No term in the module refers to FiniteCounting; the name appears only in docstrings (:15, :430). The rule-9 fold is still owed, and the coordinator's steps are set out in NOTE.md:16.
- **Fix 2:** met by narrowing. The 10/12 theorems now claim only arithmetic (:12–13, :408–423), with no HKO citation and no Jia-Zi. The docstring at :422–423 says correctly that 60 of 120 follows from :418 together with :424.
- **Fixes 3a, 3b, 3c:** met at :389–391, :398–400 and :446–448.
- **The new wall** `skipping_one_tick_misses_first_window` (:457) is right. Skipped reading 6 is 7, which gives (1,1). Steps 0–5 give (0,0), (0,2), (1,0), (0,1), (1,2) and (0,0). So claim 2 fails for an attained pair, and the periods stay positive. The docstring at :455–456 says exactly this.
- The note's lines (:437, :439) and its count of 12 public theorems match.

**Remaining, outside the module:** SYNTHESIS.md:91 still gives "干支 (10 and 12: 60 of 120 pairs)" as a tradition's case. It should read "periods 10 and 12 (arithmetic; no stored 干支 passage)" until a reading files one.
