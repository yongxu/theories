# Lane WD2-judging-together: build

Module: `Becoming.JudgingTogether` (file `overlay/Becoming/JudgingTogether.lean` in this lane folder: `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/WD2-judging-together/`).

Read `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/BUILD-COMMON.md` first and do what it says. Your design is `scout.out` in this lane folder. The coordinator's notes on it follow.

Build `jury_step`, `jury_vs_one`, `jury_tail`, `jury_vanishes`, `copy_share` and `majority_cycle` as designed.
- Keep the mixture wall as a concrete witness: at `(2,1)` copies give `1/3`, independence `7/27` and their equal mixture `8/27`, so shared influence alone does not give equality.
- State the relation to `CorrectionPopulation.independent_error_formula` (three judges, on the periphery) in the head comment. Do not import it; it is not in the core.
- Arrow is a separate lane (`WD2b-arrow`); do not build it here.
