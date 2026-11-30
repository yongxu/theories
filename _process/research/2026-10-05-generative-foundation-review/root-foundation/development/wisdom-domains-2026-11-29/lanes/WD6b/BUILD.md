# Lane WD6b-generations: passing on across generations

Read `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/BUILD-COMMON.md` first and follow it. The lane folder is `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/WD6b-generations/`. Its overlay holds the current `Becoming/PassingOn.lean` and `Becoming/JudgingTogether.lean`, exactly as they stand on the payload branch.

**Context.** `PassingOn` proves a one-handoff law. `N` learners copy one teacher; each gains a level (weight `a`) or loses one (weight `b`); the best scores +1 unless all lose (weight `b^N` of `T = (a+b)^N`). So the best beats the teacher on average exactly when `T > 2*b^N`, from a first cohort size on (`best_direction`, `first_rising_size`). Henrich's claim (2004) is about many generations: below a threshold, skill is lost across generations. That is not yet stated (`../WD6-passing-on/FINDINGS.md`, findings 4–5).

**Build, editing only `overlay/Becoming/PassingOn.lean`. Leave `JudgingTogether.lean` unchanged.**
1. **Generations as weighed courses.** Each of `G` generations copies the previous generation's best. A generation rises (+1) with weight `u = T - b^N` and falls (−1) with weight `d = b^N`, independently across generations. Model the generation course with `Typicality`'s courses and weights, with `true` for a falling generation. Prove first that this is what iterating the one-handoff law gives: the per-generation weights are exactly `best_cons`'s split, with no premise beyond independent draws across learners and generations.
2. **`generations_balance`.** The weighted count of rising generations over `G` generations is `G * u * (u+d)^(G-1)`. That makes the expected change linear in `G`. Prove it through `Typicality` totals.
3. **`lost_across_generations`.** At odd horizons `G = 2k+1`, the best ends at or above its start exactly when at least `k+1` generations rose. So where `u < d`, which is `T < 2*b^N`, below the first rising size, the share of generation courses on which the best ends at or above its start tends to zero.
   - This must go **through `JudgingTogether.jury_vanishes`** (and `jury_share` if needed), with the falling weight as `p` and the rising weight as `q`.
   - Its twin, `kept_across_generations`: where `d < u`, the share on which it ends at or below its start tends to zero.
   - At the tie `u = d`, cite `fair_stays_half`.
4. **Join to the one-handoff law.** State `lost_iff_below_threshold`: for `a > 0`, `u < d` holds exactly when `N` is below `first_rising_size`'s `k` and the tie fails. Prove it through `best_direction`.
5. **Walls.**
   - Copying one draw across all learners in every generation: rising weight `a`, falling `b`. Repeated learners give no cohort gain.
   - Generations that copy one another's luck (a shared cause across generations) defeat the vanishing. Use a concrete witness, as in `JudgingTogether.copy_share`.
   - Even horizons need the tie rule; say how it is handled.
6. Add `import Becoming.JudgingTogether` to `PassingOn.lean` and update its head comment. Every existing theorem keeps its name and statement.

Compile `Becoming.JudgingTogether` and `Becoming.PassingOn` in one scratch build of this overlay. Then update `REPORT.md`, `record.json` (extend the existing draft at `../WD6-passing-on/record.json`: copy it here and add the new laws) and `HOME.md` (extend `../WD6-passing-on/HOME.md`) in this lane folder. The reading of Henrich must say that this is a counting form with one-level steps; Henrich's model has Gumbel gains growing with ln N. Your final answer is `REPORT.md`.
