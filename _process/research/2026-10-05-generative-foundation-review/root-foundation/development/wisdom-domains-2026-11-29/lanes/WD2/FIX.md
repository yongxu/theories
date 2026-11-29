# WD2 fix decisions
Apply findings 1–12 of FINDINGS.md.
- **Finding 1:** add `jury_improves` (`0 < q`, `q < p`: `errorMass p q (k+1) < (p+q)^2 * errorMass p q k`) with a short binomial-positivity lemma, so that "each added pair strictly lowers the share" is a theorem. Then fix every telling's premises.
- **Finding 2:** add `fair_stays_half`.
- **Finding 3:** add the per-judge shares to `mixture_wall`.
- **Finding 4:** the reading as the reader words it, citing *Politics* III.11 or the 吳子 passage from FROM-WT.md.
- **Finding 5:** state the premise-free identity as the law (the majority amplifies whichever side is ahead) and derive the current `jury_step` from it.
- **Finding 11:** name the periphery recognitions in the head comment.
- **Finding 13:** add only the record's history item. The joins are later pieces; name them in REPORT.
