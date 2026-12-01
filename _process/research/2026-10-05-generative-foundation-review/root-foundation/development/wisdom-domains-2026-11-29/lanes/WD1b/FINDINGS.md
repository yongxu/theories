*Opus reader, read-only; written down by the coordinating session from the reader's final answer.*

The harness would not let me write `FINDINGS.md`, so the full findings are below for the coordinator to save to `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/WD1b-numeraire/FINDINGS.md`. I ran no Lean, tests or builds; I only read the files and the code the proofs call. I did not judge `superseded/`.

**Verdict: ready after fixes 1–5. Fixes 6–15 are optional.** The Lean says what it is meant to say. Every fix is to the tellings.

## The six things you asked about

1. **`kelly_numeraire` is the fixed-horizon numeraire bound.**
   - `stakeWealth` (L69–72) puts the newest outcome at the head and reads the stake from the tail. That is the order of `Typicality.courses`, so each stake sees only the earlier course.
   - The event `r·K·cⁿ ≤ H·Sⁿ` means the policy's wealth is at least r times the benchmark, so "reaches" is right.
   - The cap is used only through `adaptive_total`. `0 < c` is used only to cancel `(2c)ⁿ` (L127). There is no edge premise and no grid premise.
   - The statement matches the critic's version exactly. The head comment (L21), `HOME.md` and the record's `does_not_show[7]` all say it is not Breiman's almost-sure optimality.
2. **`below_every_fraction` is proved through the old laws, and nothing claims almost-sure convergence.**
   - It calls `bet_hedging` by proof term at L523, at `(s*u, s*d)` against `(s*c−1, s*c−1)`.
   - It reaches `FreeEnergyCounting.bernoulli` at L486 through `scaled_holding_gap`, and calls `powers_outgrow` (L524) and `mass_mono` (L535).
3. **The critic's frozen tests are decide checks in the Lean** (unnamed `example`s, L649–656). I recomputed all of them by hand:
   - wealths 12, 12, 10, 2 in `courses` order, and event masses 4 and 0;
   - fraction masses 42 and 11.
   - The test policy meets the cap.
4. **The walls witness what they claim.**
   - `numeraire_walls` has two one-step cases (n = 1), each breaking one premise:
     - c = 0 with stake 0: the cap holds, both courses pass, and 2·2 > 2.
     - c = 1 with stake 2: c > 0 holds, and 3·1 > 2.
   - The head comment's "one step" wording (L44–45) matches.
   - `fraction_without_gap` shows that the gap must be strict: with u = d = c and f = 1, every course passes.
5. **All 22 earlier statements are unchanged.** By diff, the only old declaration touched is the body of `kelly_ahead`, which now calls `kelly_factors`.
6. **The record's shape is sound.**
   - Every field is within its cap.
   - The statement contains no Lean names.
   - All six dependency records exist and declare the theorems their details claim.
   - Every `does_not_show` witness is listed in `references`.
   - The sha256 matches the overlay.

## Findings

1. **Imprecise: "Kelly's wealth" when q > p.**
   - Places: `record.json` hypotheses[1] (line 79), statement (line 12), law 6 and the correspondence; `HOME.md:2`; `REPORT.md:3`; the docstring at L118.
   - `kelly_numeraire` holds for every p, q, but `kelly_wealth` needs q ≤ p.
   - When q > p, K/Sⁿ is the proportional allocation that bets (q−p)/S on the down outcome. None of the up-side stake rules in this module can place that bet.
   - Fix: add a clause such as "K/Sⁿ is the proportional (Kelly) allocation p/S, q/S; for q≤p it is the up stake (p−q)/S; the bound holds at every p, q."
2. **Imprecise: the `kelly_numeraire` docstring (L118–119) says neither "fixed-horizon counting form of the numeraire property" nor "not Breiman's almost-sure optimality".** The critic made that sentence the condition for keeping the name. Fix: add it to the docstring. The head comment already has it.
3. **Imprecise: `HOME.md:4` says "the horse-race Kelly law" without "fully invested".** The critic noted that the cash-reserve case under subfair odds is not what `bound` states. Fix: add "fully invested, at fixed odds", as the head comment and the record already say.
4. **Imprecise: `HOME.md:4` says "finite survival gives a reason to hold back".** That draws a "should" from the theorem. Fix: use the record's wording, "a consequence of holding back", with the saying and the warning going further.
5. **Imprecise: the enumeration counts in `validation_scope` (`record.json:126`) and in REPORT's Verification section.**
   - The 95,732 and 4,572 configurations test `typical_order`'s reversed-endpoint bound, not the new laws.
   - The new laws' Python checks are the frozen instances, the all-in equality up to n = 10, and the two walls.
   - Fix: say which law the counts test.
6. **Nit: "This is the fixed-horizon numeraire property"** (head comment L20–21, the correspondence, the alias). The Lean proves the Markov tail bound. The expectation form is `adaptive_total`. Fix: say "its Markov form".
7. **Nit: `HOME.md:2`, "The larger up/down block uᵖdᑫ ties or loses on at most C/n".**
   - C is not defined. This repeats WD1's finding 10.
   - uᵖdᑫ names the larger block here, but the smaller block in the next sentence and in the Lean.
8. **Nit: `HOME.md`'s Lean list omits `allIn` and `survives`, though the paragraph states both.** Also, "stake rule" does not say that the rule may adapt to the earlier course.
9. **Nit: the record statement says "ends below every fixed fraction … on such a share".** In the Lean the share depends on the fraction. Fix: "below each fixed fraction … on a share tending to one".
10. **Nit: L45 says the uncapped wall fails "because natural subtraction truncates its loss".** That is only the Lean's mechanism. In ordinary arithmetic the loss would make wealth negative, and Markov's argument needs non-negative wealth, so the cap is needed either way.
11. **Nit: two joins are not labelled.**
    - `kelly_ahead`'s old local facts became a call of `kelly_factors`, a small union by proof. The head comment, REPORT and the record's history do not say so.
    - The f = 1 case of `below_every_fraction` is `bet_hedging` at (c, c), a recognition. REPORT calls it "specializes".
12. **Nit: hypotheses[0] says "p+q>0 follows from a strict block gap".** `kelly_numeraire` has no gap, so reading its bound as a share needs p+q > 0 as a premise of its own.
13. **Nit: repetition and long items.**
    - Laws 4 and 5 both say that the stake p−q has numerators 2p, 2q.
    - Law 7 repeats law 0's mean.
    - Several laws, and hypotheses[1], run to three or four sentences, which the record check will warn about.
14. **Nit: `STATE.md` says `fraction_without_gap` "does not prove" the identical-factor tie.** It does prove it for identical holding factors at every p, q, c, n, and the `(5,5)` case in `boundaries` is an instance of it. The record's witness is still correct.
15. **Nit (carried from WD1): `"status": "open"` (`record.json:8`).** The history defers it to landing, so keep it on the landing list.