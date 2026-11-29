# WD4 reader findings (Opus reader, read-only; written down by the coordinating session because the reader could not write files)

**Verdict: ready after the listed fixes.** (a) Admission diff confirmed: two hunks; `fitsBand_iff_within_margins_at` moved byte-identical (main 665–688 → overlay 592–615); `supported_iff_within_margin_at` keeps docstring and statement, body 6 → 3 lines; 84 compiled signatures matched (cx log event 137). (b) The rule is prospective (at intake `i`, `step` compares the grade at `i + 1` before taking that unit) and the tellings say so. (c) `split_stop` calls `agree_refutes_closed_cert` faithfully, but a direct proof is one line, so nothing is saved. (d) Reward overoptimization is worded only as a reading. All other claimed calls present; every wall a real witness; record within caps; dependency ids exist; hashes match.

1. **wrong** – record.json 42–47, 60, 123–129, 138–144, 165 claim `fitsBand_iff_within_margins_at` (a law of `a-need-with-a-cap`) and `supported_iff_within_margin_at` (of `closing-needs-net-draw`); no `Measure` declaration uses `Admission`. Drop these and record the union in those two records' history. `a-need-with-a-cap` already has a formal-reuse edge to `closing-needs-net-draw`; the natural new edge would make a dependency cycle (`registry.py:1221`). At landing, 28 records that pin `Admission.lean`'s current hash will show drift.
2. **imprecise** – record statement (line 12): "a proxy rising past a strict peak" reads as the proxy's peak; say the condition grade's peak.
3. **imprecise** – HOME: "every optimum … has the least grade on the flank" — the optimum is only among outcomes from the peak to the bound (Measure.lean:36–37, 70–72).
4. **imprecise** – HOME structure: the label "(finite intake grid, natural grades)" also covers the band-theorem sentence (a World result); no anchor, no record link; the kernel join through `split_stop` not told. Move the Admission sentence into `#r-a-need-with-a-cap`; anchor and link the Measure one.
5. **imprecise** – no telling names 过犹不及, 知足, 知止 or the Greek–Roman Absent line (correspondence_groups.json:2190). Add a reading: the two-sided peak is a premise; 知止 reads as the look-ahead stop; the result does not show "too much … ends a formation".
6. **nit** – `correspondence` should say the falling flank is assumed, not derived.
7. **nit** – record 36, 57 say "peaks", but `split_stop` holds for any designated intakes `a < b`.
8. **nit** – main theorems lack docstrings; give `split_stop` one with its instance mapping.
9. **nit** – `postpeak`'s first conjunct is premise `R` itself; ROW.md credits `least_of_room`, which belongs to `flank_least`.
10. **nit** – walls: `plateau` only computes the orbit (add `¬ Peak 2 2 (fun i => min i 1)`); `flat_proxy` refutes `Room`, not `flank_least`'s conclusion; `does_not_show` items should lead with the non-implication.
11. **nit** – the Admission union is told in Measure's header (line 15); Admission's own docstring and account should say it.
12. **nit** – `build.out` is a copy of the report; the final clean JSON (all three modules) is only in the cx log event 130 — save it in the lane. `Retaining` also calls the floor theorem (Retaining.lean:196–235) and was not built; the core run covers it.
13. **nit** – no rule-9 reason for the leaf; needs its `CORE` entry in `check_becoming.py`.

## Coordinator's decision (AI-written)
The `Admission` union is withdrawn: 3 lines saved against 28 records whose source hash would drift and a dependency edge the registry would reject as a cycle. The floor theorem is told as a case of the band theorem by recognition (one instance), in the `#r-a-need-with-a-cap` home paragraph; `Admission.lean` is not edited. The hormesis law from row WT's medicine reading is added to `Measure` in the fix pass.
