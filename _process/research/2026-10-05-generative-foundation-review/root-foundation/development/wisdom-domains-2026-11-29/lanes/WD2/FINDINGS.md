*Opus reader, read-only; written down by the coordinating session from the reader's final answer because the reader could not write files.*

# WD2 judging together: reader's findings

I read `overlay/Becoming/JudgingTogether.lean` (its sha256 `a67e9dfd…6a222` matches `record.json`), `REPORT.md`, `record.json`, `HOME.md`, `scout.out`, `BUILD.md` and `check_enum.py`. I also opened the parts of the stock the proofs call:
- `Typicality` (`weight`, `courses`, `atLeast`, the `total_*` laws, `weight_pow`, `concentrated`)
- `ConditionalWeights` (`Share`, `share`, `mass_congr`, `mass_eq_total`, `whole_typical`)
- `Cascade` (`Turns`, `acts`, `Turns.Copying.turns`)
- `Loops.binom`, `Resolution.powers_outgrow`, `ReadInTime.powers_eq_pow`
- the periphery's `CorrectionPopulation.lean`

I ran no Lean and no tests.

## What checks out

- **`jury_share` (lines 238–240) does what is claimed.** True records an error, with weight `q`. The part of the share is the mass of `maj` on the courses of `2k+1` steps, which `total_congr_mem` turns into `errorMass p q k`. The whole is `(q+p)^n` from `whole_typical`, commuted. So the counted `E(k)` is the share of the same `maj` test that `copy_share` uses, and no premise is needed.
- **`jury_vs_one` (165–166) is exactly "no worse than one judge".** It proves `E(k) ≤ q·S^(2k)` under `q ≤ p`. One judge's share is `⟨q, S⟩`, and `E(k)·S ≤ q·S^(2k+1)` follows. Equality holds at `k = 0` and at `p = q`. The record's wording at record.json:28 is exact.
- **`jury_step` (128–130) is an exact identity**, `E(k+1) + C(2k+1,k)(pq)^(k+1)(p−q) = S²E(k)`, under `q ≤ p`. The REPORT table and the record's `laws` match it.
- **`jury_tail` and `jury_vanishes`.** `jury_tail` is `concentrated q p (k+1) (2k+1)` with `u = p` and `v = q`; I checked this by hand. `jury_vanishes` says that for every M the share eventually falls below 1/M, under `q < p`.
- **`copy_share` (279–282) is an equality of shares, part and whole**, for any list of worlds, any weighting and at least one report.
- **Every claimed call is present in the proof bodies.** Pascal recursion enters through `Loops.binom`'s definition, not a lemma. `Turns.Copying.turns` enters through its definition. No telling claims `reaches_first_only` is called, and it is not.
- **The link to `CorrectionPopulation.independent_error_formula` is worded as a recognition with no proof term** (head lines 18–20, record.json:99). The module does not import the periphery, and the arithmetic holds: `(3q²p+q³)/S³ = 3x²−2x³` at `x = q/S`.
- **The shared-cause wording does not overreach in this lane.** HOME, the record and REPORT all say "copies" or "copying the first", which is what `copy_share` gives. `mixture_wall` is a real witness that partial sharing gives a share in between: 9/27 for copies, 7/27 for independence, 16/54 for the equal mixture.
- **The other walls are real witnesses.** At (1,2) the three-judge share is 20/27, above one judge's 2/3, so `jury_vs_one` needs `q ≤ p`. An even jury with ties counted wrong errs on 5/9, above 1/3. The arithmetic checks: 4, 20, 5, 7, 51, and 51+12 = 63 = 9·7.
- **The record follows schema 2.** All caps hold: statement 251 of 300 characters, longest law 185 of 420, longest `does_not_show` item 188 of 240. `statement` has no Lean names. Every declaration named in `laws` and as a witness is in `references`. All eight dependency and related ids exist in `results/records/`.

## Findings

1. **Imprecise: "each additional pair strictly lowers the share" is not stated in the Lean, and one telling drops its premise.**
   - REPORT.md:1 says: "When errors have positive weight, each additional pair strictly lowers the share." Read alone, this is false at `p = q > 0`: the gain term has the factor `p−q = 0`, and the share stays 1/2.
   - Strict decrease follows from `jury_step` only with `0 < q < p` and `C(2k+1,k) > 0`. The core has no binomial positivity lemma (I grepped `Becoming/*.lean`).
   - HOME.md:2 has the right premises but still reads strictness off `jury_step` without saying so. ROW.md's "strictly less when 0 < q < p" and the record title's "improves" rest on the same unproved step.
   - **Fix:** write "when 0 < q < p" in REPORT.md:1. Then either add `jury_improves (0<q) (q<p) : errorMass p q (k+1) < (p+q)^2 * errorMass p q k`, with a few-line binomial positivity lemma, or say in each telling that strictness is arithmetic read from `jury_step`'s gain term.
2. **Imprecise: the wall for `jury_vanishes`'s premise `q < p` covers one size only.**
   - `errorMass 1 1 1 = 4` (line 304) is the share at k = 1. It cannot refute "from some K on, for every k". Head line 29 and record.json:73 lean on it.
   - **Fix:** add `fair_stays_half : errorMass p p k = p*(2p)^(2k)`, by induction from `jury_step p p`, whose gain term has the factor `p−p = 0`. Then M = 2 fails at every k.
3. **Imprecise: the mixture wall's "individual error 1/3" is not stated in the Lean.**
   - record.json:68 needs each judge's share in the mixed model to be one judge's share. `mixture_wall` (293–301) proves only the three majority shares. The claim is true: each judge errs on 18 of 54.
   - **Fix:** add conjuncts by `decide` that each judge's share in the mixed model is 18 of 54.
   - Optionally, define `copiedError` (line 291) through `Turns.Copying.turns`, so the copy branch is `copy_share`'s copying rather than a separate `List.replicate`.
4. **Imprecise: the wisdom sentence is missing.** 兼听则明，偏信则暗 appears in no telling: not the head comment, REPORT, HOME, or the record's `correspondence`. FIX-COMMON asks for a reading in HOME and in `correspondence`. A suggested wording:
   - Read as 兼听则明，偏信则暗 (a reading, not a theorem). The theorem gives that a majority of independent judges, each more often right than wrong, errs no more than one judge and ever less as the jury grows. Copies of one source err exactly as that source.
   - The saying claims more, and the theorem bounds it. Judges worse than chance make the majority worse (2/3 to 20/27). Partial copying gives only part of the gain (8/27). Hearing here is a majority count, while 兼听 is a ruler weighing many advisers. 偏信则暗 matches `copy_share` only as "no gain beyond the one source", not as a loss.
   - Row WT's 吳子·圖國 passage (FROM-WT.md:17) or Aristotle's *Politics* III.11 (FROM-WT.md:22) could be cited beside it.
5. **Nit: `jury_step`'s premise `q ≤ p` is there only because of natural subtraction.** The proof's `add_right_cancel` step already holds the premise-free identity `E(k+1) + C·(pq)^(k+1)·p = S²E(k) + C·(pq)^(k+1)·q`. It also covers judges worse than chance: the majority amplifies whichever side is ahead. Consider stating that as the law and deriving the current form from it.
6. **Nit: `jury_tail`'s premise has no wall.** The (1,2) witness satisfies the tail bound (20 ≤ 32). `errorMass 0 1 1 = 1`, above the bound of 0, would show the premise is needed. Head line 17 also files `jury_tail` under "For q < p", but its premise is `q ≤ p`.
7. **Nit: "cycle" says more than the Lean states.** The `majority_cycle` docstring at line 322 ("C beats A") and head line 30 say more than the statement, which proves only intransitivity. Add `beats cycleProfile .c .a` by `decide`, or say "intransitive".
8. **Nit:** record.json:73 lists two facts but states no non-implication. Lead with "Without q < p, adding judges need not lower the error share".
9. **Nit:** record.json:11 says "falls to zero". It should be "tends to zero": the share never reaches zero when q > 0.
10. **Nit:** record.json:22's "Exactly k or k+1 old errors can change the verdict" describes how the proof goes, not what the declaration states. Move it to HOME or mark it as the proof's route.
11. **Nit: name the other periphery recognitions.**
    - `shared_error_no_gain` is `copy_share` at three reports.
    - `independent_gain` is the k = 0 strict case of `jury_step`.
    - `common_mode_floor` and `common_mode_floor_any_count` are the stock's common-shock form of a shared cause. The core module does not have it, so a telling of "shared cause" beyond copying should point there.
    - ROW.md's "extends … to every odd size" should say "by recognition".
12. **Nit: HOME.md:2.**
    - It does not cite `jury_vs_one`, which is the record title's claim.
    - It does not name `majority_cycle`.
    - The mixture sentence omits the copies' 1/3 and its point: partial sharing gives a share between the two.
    - The neighbouring paragraphs write the record link as "(record)", lowercase in parentheses.
13. **Nit: optional joins.**
    - The independent jury reads courses directly, not through `Turns`. An independent law (`law n o _ = o`) would put copying and independence in one setting.
    - PL's unlanded `SurvivingDraws.copied_does_not_decay` (unanimity on copied draws) is a sibling of `copy_share`. A `copy_share` for any test `f` with `f (replicate (n+1) b) = b` would cover both.
    - The record's history lacks FIX-COMMON's draft item ("draft; status set to recorded-checked with the core receipt at landing").

**Verdict: ready after the listed fixes.** Findings 1–4 should be fixed before landing; findings 5–13 are optional sharpenings.