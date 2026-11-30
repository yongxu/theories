## Second reader's report: row FW1, `Becoming.RingTurns`

**Verdict:** The Lean says what it proves. Every main theorem's premises and quantifiers match its docstring, no premise is vacuous, and the walls fail the premise each names. The problems are all in prose: two must be fixed in the landing text, and the rest are should-fix or notes. I wrote nothing and ran no builds.

What I read:
- the module, `/Users/ren/theories/tmp/frontier-wave1-1201/FW1/Becoming/RingTurns.lean` (all 620 lines);
- the implementer's report, `/Users/ren/theories/tmp/frontier-wave1-1201/FW1/REPORT.md`;
- the board row, `/Users/ren/theories/_process/board/rows/FW1.md`;
- Candidate B in `/Users/ren/theories/tmp/frontier-2026-12-01/w-reversal.md` (lines 188–248);
- the landed `RunTurns.lean`, the `rests_on_band` statement in `BandRest.lean`, `LoopReturn.returnMap`, `Withholding.Ring`, `Hexagrams.waxWane`, `rising`, `run_six_steps`, `first_return` and `fourth_step`, and `HexagramSequences.waxWane_twisted`;
- `LeftOfRenewal` on branch `claude/sa-left-of-renewal-20261130`, read with `git show`.

### 1. Main theorems against their docstrings

- **`ring_return` (l.147) and `sampled` (l.164).** Correct and premise-free.
  - `around f i j = links f i j ++ f 0 :: links f 0 i` (l.97) gives links `i+1 … i+j`, then `f 0`, then `1 … i`. That is the right order round the ring whose last index is `i+j`.
  - The composite is literally `LoopReturn.returnMap`, not a new definition.
- **`around_link` (l.275).** Its statement matches the docstring.
  - `ringReversals rev m` counts the reversing links among `0 … m`: `reversals rev a j` counts `a+1 … a+j`, and `cond (rev 0) 1 0` adds link 0.
  - `Link.comp` (l.216) handles all four sign pairs correctly.
- **`even_returns` (l.303) and `odd_returns` (l.331).** The premises are as stated: `signed` for every `c ≤ m`, a start within the band, and the parity.
  - The quantifiers are right: "every `t ≥` threshold, every `i ≤ m`".
  - The threshold argument (`divide` and `count_late`) is sound. With `t = r + k·n` and `r < k`, `k·hi ≤ t` gives `hi ≤ n`.
  - `rests_on_band` gives `N ≤ hi`, and `reversing_period_two` requires `hi + hi ≤ n`, which is exactly what `odd_returns` supplies.
- **`reflecting_returns` (l.381) and `reflecting_never_one_circuit` (l.395).** Correct, from every step, as the docstrings say. The `hi`-odd argument through `odd_double` is sound.
- **`shift_exact` (l.437) and `twisted_exact` (l.485).** Both are correct.
  - Each shows a return at `k` (or `2k`) from every step, and a joint state different from the start at every earlier step. "Returns first at" is therefore literally proved.
  - `twisted_exact` additionally shows that no condition is ever had again one circuit later.
- **`pair_four` (l.529).** Checked by `rfl`, and matches the reader's example.
- **`one_link_reversing` (l.547).** Its statement has exactly the shape of `RunTurns.reversing_period_two` (l.128–130), with the same `hi + hi` threshold.
- **`one_link_keeping` (l.558).** It states "still from `hi` on", which is equivalent in content to `rests_on_band`'s `∃ N ≤ hi, StillFrom …` (BandRest l.48–49), though not the same shape.
- **Counts.** 40 theorems and 16 defs, so 56 declarations, as the report says.

### 2. "Makes X a case" claims

- **`reversing_period_two` and `rests_on_band` as one-link cases.** These hold by restatement only, and in the reverse direction from rule 4. `odd_returns` and `even_returns` are proved by calling these two laws on `G_i`. Specialising back to `m = 0` checks consistency; it makes neither law a case of a more general proof, and no proof is retired. The report says "by restatement" (§3), but the row and the module docstring (l.30–32) do not.
- **`Withholding.Ring` as the untwisted case.** Not a Lean case. Its carrier is `Ring → Prop` with `answers Waits` (Withholding l.354–385), not levels on a band. The report says this correctly.
- **The Yijing as the twisted ring of six.** A reading only; no instances module was written.
  - The reading is consistent: `waxWane ⟨a,…,f⟩ = ⟨!f,a,b,c,d,e⟩` is `step 5 twist` with index 0 at the bottom.
  - `rising 0` is all `false`, so `first_return` corresponds to `twisted_exact 5`.

### 3. Walls

- **`wall_neither` (l.573).** It meets the other premises. `ThreeCycle.keeps` gives band-keeping up to 3, the start is 1 ≤ 3, and it fails only the sign premise (`ThreeCycle.neither`). Its conclusion refutes both period 1 and period 2. However, the theorem's statement does not carry `keeps` or `neither`, and the docstring cites `neither` but not `keeps` (see S5).
- **`wall_unbounded` (l.598).** `y + 1` keeps the order and fits no band, and it is never had again. Correct. That the other premises hold is obvious but not stated.
- **`wall_rest_of_odd_loop` (l.613).** `2 − y` is `Reflects 2 _ true` with start 1 and an odd loop; it fails only "hi odd". Correct as a wall for `reflecting_never_one_circuit`, and as a counter-example to "odd ⇒ returns reversed".
- **`twisted_exact` as the parity wall for the even conclusion.** It meets band, start and signs, and fails parity. Correct, but its links are never shown to satisfy `Link` (see S5).

### 4. Findings, rated

**Must fix before landing**

**M1. The landing text, not the Lean.** The board row says:

> "an odd number makes it divide 2k, with the pattern returning reversed after one circuit"

This is false as a claim about what landed. `wall_rest_of_odd_loop` returns as itself, and so does any constant link counted as reversing. Corrected sentence:

> "an odd number makes it divide 2k (from a stated step on), the loop's return map reversing the order; where every link is the identity or the reflection hi − y, the pattern comes back as its reflection after one circuit, and with hi odd never as itself."

**M2. The landing text, if carried over as done.** The row says:

> "It would make … `Withholding.Ring`'s rings of waits its untwisted case; the Yijing's waxing and waning … is its twisted ring of six, joined beside the instances"

Neither is in the Lean. The landed row or record must say:

> "`Withholding.Ring` is read as the untwisted ring of three (not a Lean case: its carrier is Prop-valued); the Yijing join to `Hexagram.run_six_steps` is not yet built (an instances module mapping a hexagram to six levels in {0,1})."

**Should fix**

**S1. Implementer's report, opening line.** It says:

> "I proved row FW1's candidate … as written."

This is overstated. The middle of conclusion 3 was not attempted (the report's own §2), and the case claims were not made. Corrected:

> "I proved conclusions 1, 2 and 4 of the candidate, its period-2k bound and its two-valued clause in conclusion 3; the 'exactly where a rest, otherwise straddles' clause was not attempted."

**S2. Module title (l.5): "A ring answers itself reversed".** Read literally, this holds only for reflecting rings with odd `hi`. Suggested:

> "A ring answers itself through its loop: the sign of a loop bounds its return"

Or keep the title and add "(its return map reverses the order where the loop is odd)" in the first paragraph.

**S3. Module docstring (l.41–42).** It says:

> "For two values it is the known rule of Boolean circuits: positive loops of length k have periods dividing k, negative ones periods dividing 2k."

The reader cited this from memory and did not check it (w-reversal l.241). Rule 1 asks the telling to say how far it has been seen. Corrected:

> "For two values this agrees with the rule for Boolean automata circuits as the reader recalled it (Demongeot, Noual and Sené 2012; not checked here)."

**S4. Module docstring (l.30–32) and the row: "One link is the old law" / "its odd case is `RunTurns.reversing_period_two`".** Add: "by specialisation; the ring laws are proved through these two laws, so this recovers them and retires no proof."

**S5. Program-checked premises for the attainment witnesses and walls.**
- The module never proves that its reflecting witnesses (`twist`, `same`, `2 − y`) satisfy `Link`. So "the bounds are attained" and "an odd loop can come back as itself" are not checked by the program against `odd_returns`' and `even_returns`' own premises.
- Fix: add a three-line lemma `Reflects.link : Reflects hi g b → Link hi g b` (the reflection `hi − y` is antitone and keeps the band).
- Conjoin `RunTurns.ThreeCycle.keeps ∧ RunTurns.ThreeCycle.neither` into `wall_neither`'s statement, or at least cite `keeps` in its docstring.

**S6. Implementer's report wording.** It says:

> "compiles clean in 4 of the 60 Lean runs"

This reads as if only 4 runs were clean. Corrected: "used 4 Lean runs of a cap of 60; the final compile is clean (`unclean` empty, `with_axioms` `{}`)."

**Notes**

**N1. Ring direction: clean.** The module imports only `Becoming.RunTurns` and `Becoming.LoopReturn`. Their transitive closure is 90 modules, and none is in `INSTANCES` or `APPLICATIONS` (`check_becoming.py` l.140–141). `RegimeMargin` and `BandRest` come in through `RunTurns`.

**N2. Rule 4, duplication.**
- `RingTurns.odd` is a third identical copy: `Identity.odd` (Identity.lean l.1371) and `FamilyLaxViability.odd` (l.495) have the same equations.
- `flips` is Init's `xor` (`abbrev xor : Bool → Bool → Bool := bne`, Init/Data/Bool.lean l.28, toolchain v4.30.0-rc2).
- `RingTurns.divide` duplicates `ReadingSchedule.halves` generalised. It is fine as is, but it could move to `CoreHelpers` if more modules need it.

**N3. A missed simple statement, and a join.**
- `ring_return` already gives, at every step, `x_i(t+k) = x_i(t) ↔ G_i(x_i(t)) = x_i(t)`. This is the "exactly where a rest" half of conclusion 3, provable now as a one-line corollary without `LeftOfRenewal`. Only the straddle needs that branch.
- After TR-30L lands, `LeftOfRenewal.fixed_unique_of_reverses` applied to an odd `G_i` gives: each condition of an odd ring has at most one level that comes back as itself after one circuit.

**N4. The Suwen reading.** The reader's "亢則害 is the ring without it" does not match what the Lean shows. An `s = 0` ring on a band returns with period dividing k (`even_returns`); it does not run on. The only "runs on" in the module is `wall_unbounded`, where there is no band. A recognition of 亢則害 should cite the loss of the band, or say plainly that the Lean shows circulation, not runaway.

**N5. Thresholds.** `(m+1)·hi` and `(m+1)·(hi+hi)` are indeed sharper than the reader's thresholds. Their sharpness is shown only at k = 1, so "sharper" is right and "sharp" would not be.

**N6. Constant links.** A constant link both keeps and reverses the order, so its sign is the caller's choice, and both parity conclusions then hold. "The sign decides its return" is accurate as a bound (k versus 2k), not as a dichotomy of behaviour.

**N7. The coordinator's note on `ConservedPeriodThree`.** It is consistent with the branch: `conserve` (LeftOfRenewal l.478) has each coordinate read both, so that model is not a ring.