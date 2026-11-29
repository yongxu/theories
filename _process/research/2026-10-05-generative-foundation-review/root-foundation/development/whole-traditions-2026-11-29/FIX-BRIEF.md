# Row WT, stage 2: the fix round

*29 November 2026, late. Claude session holding row WT. AI-written.*

An independent reader (Claude Opus) read your module and signed it with fixes. Its report is `tmp/whole-traditions-2026-11-29/lean/<lane>/READER.md`.

Apply **every** fix it lists. Where a fix offers two ways, take the one that makes the Lean say more, not less: push a statement to its end rather than only narrowing its words. Your card's section below names the hard ones.

**Workspace and build.** As before:
- edit only `tmp/whole-traditions-2026-11-29/lean/<lane>/Becoming/<Name>.lean` and your `NOTE.md`;
- build only your module, through the queue, with the same `scratch_build.py` command;
- the result must be clean, with an empty `with_axioms`;
- use at most 20 more runs.

When the module is final, copy it over its twin in `tmp/whole-traditions-2026-11-29/lean/all/Becoming/`, so that the combined overlay holds your latest file.

**NOTE.md.** Rewrite it to say:
- what each theorem now proves, with its premises;
- the join, exactly: whether the old law is now a case of yours (proved from it), or yours only uses it;
- the board rule 9 fold that is owed, if any;
- which reader fixes you applied, and any you could not apply, with the reason.

Your final answer is at most 150 words: the fixes applied, the new join, and the build result.

## Per lane

- **L1.** The gap in `theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md:209` (有限列出的条件、各形成有其需要与可取之条件) asks for division across **several** conditions. Push the law to that:
  - Conditions are listed without repetition, each with a provision. Formations each have a whole-number need and a decidable set of conditions they may draw from.
  - A division assigns each unit of need to a permitted condition, within every condition's provision.
  - Prove: a division exists exactly where, for every sublist of formations, their total need is at most the total provision of the conditions they reach. Do it by expanding to unit tokens and using your `assignment_iff_hall`.
  - Then join the flow at **every** condition: under a division, the draw at each listed condition is within what is given to it, by `withinJoint_of_plan` applied per condition with the footprint of the units at that condition. Make eligibility reach the result.
  - Keep the 國蓄 obstruction as a theorem: the headcount division law holds while no assignment exists.
  - Apply the reader's telling fixes.
- **L2.** Make `cycle_needs_three` call `Gluing.Cycle.met_iff_even` (`Gluing.lean:811`) for its "two reports fail" half, or derive the half from it. Then apply the other fixes, among them the Wŏnhyo attribution.
- **L3.**
  - Derive the triangle firing case **from the law**: prove local joinability and a decreasing rank on the firing system, then apply `one_end_of_joinable_forks`.
  - For `normalForm_iff`: build a real case if the reader's finding allows one. Otherwise state honestly that the module only uses `normalForm_iff`, give the fold owed, and record the failure the reader found at the stock `Triple`.
  - Recast the Pāṇini telling as the reader says: a precedence rule is needed exactly where a fork does not rejoin, so vipratiṣedha is the wall's case.
- **L4.** Apply fixes 1 and 2 both:
  - derive `total_cannot_decide_receipt` from `Becoming.Kernel.Modal.exactSummary_iff_fibers` (`Kernel/Modal.lean:196`);
  - prove that no ledger whose test after a boundary is a function of the carried total alone equals the retained ledger on both `[[a],[a]]` and `[[b],[a]]`, under `a ≠ b`, `w a = w b` and `0 < w a`.

  Then the title's claim is a theorem. Apply fixes 3 to 5; the 王安石 error is already corrected in SYNTHESIS.md.
- **L5.**
  - Import what you use, or call the kernel lemma inside the coprime case.
  - 干支: cite a stored text where the sexagenary pairing is stated. Search `sources/` for 六十甲子 and for 甲子, 乙丑. If none is stored, keep the arithmetic theorem and drop the historical claim from the docstring.
  - Apply the docstring fixes.
- **L6.**
  - Narrow the join's docstring to what it uses: the draw equals the total withdrawn on the whole tree.
  - Narrow the two case docstrings to what the reading supports.
  - State that Gale's capacitated feasibility is the general law still owed.
