# WT L5 · Two periodic readings

For positive periods `p` and `q`, read step `t` by its two remainders.

- `phases_meet_iff` proves that phases below their respective periods occur together exactly when they agree modulo the gcd.
- `same_phases_iff_same_mod_lcm` proves that two steps give the same pair exactly when they agree modulo the lcm.
- `unique_hit_in_lcm_window` gives exactly one occurrence of any attained pair in every window of lcm consecutive steps.
- `first_joint_return` proves that the lcm is the least positive step with both remainders zero.

**Cases and reader fixes.** `first_return_260_365` gives 18,980 as the first positive joint return. Quiriguá Stela C records one paired date. The museum’s calendar guide gives the periods and the return. `zero_one_never_meet_260_365` proves the common-origin exclusion of phases 0 and 1 stated in WT reading §E.1. [Stela C, A3–A8 and B14–B15](https://maya.nmai.si.edu/sites/default/files/resources/Quirigua%20Stela%20C%20Deciphered.pdf) · [The Maya Calendar System, pp. 8–10](https://maya.nmai.si.edu/sites/default/files/resources/The%20Maya%20Calendar%20System.pdf)

`first_return_10_12` gives 60. For in-range indices, `phases_meet_10_12_iff_parity` characterizes occurrence by equal parity. `sixty_of_120_pairs_agree_in_parity` counts 60 such pairs out of 120. The search in `sources/` for 六十甲子 and the sequence 甲子、乙丑 found individual dated examples only. The revised docstrings present the arithmetic.

Reading §E.1 places skipped days outside the model. On the same 2/3 clock with tick one skipped, `skipping_one_tick_breaks_six_step_return` exhibits a return at observed step five and a miss at six. `skipping_one_tick_misses_first_window` proves that the attained pair (1,1) occurs at step six and is absent from steps zero through five.

**Join and rule 9 fold.** For bounded phases and any starting step, `two_three_hit_from` derives the kernel’s `coprime_phase_hits_overlap_from` from the gcd-one criterion and the six-step window theorem (TwoCycles.lean:437,439). The only import is now `Becoming.CoreHelpers`. The coordinator can import this law into `Kernel.FiniteCounting`, replace the proof at line 233 with this corollary, take its start-zero case for `coprime_phase_hits_overlap` at line 191, and retire the case split and the four `add_six_*` and `mul_six_*` helpers.

**Private lemmas.** `fix_pointwise` unfolds decreasing natural-measure recursion when its step respects pointwise equality. `gcd_equation`, `gcd_base` and `gcd_step` give Euclid’s equation, its zero case and its positive step. `gcd_divides` gives both divisibilities. `gcd_pos` gives positivity for positive first input.

For positive moduli, `drop_periods` discards whole periods, `reduce_shifted_offset` reduces an offset before addition, `mod_zero_iff_dvd` characterizes zero remainder, `reduce_mod_of_dvd` projects to a divisor, and `same_after_iff_dvd` characterizes phase-preserving shifts.

`balanced_gcd` balances the gcd and two natural linear combinations of the periods. For positive periods and bounded phases, `hit_of_balance` constructs a meeting from equal phase-plus-combination totals and `hit_of_agree` constructs one from gcd agreement. `lcm_eq_of_mul_eq` identifies the factor multiplying a positive gcd to give the product. With positive first input, `lcm_factors` proves both periods divide the lcm and gcd times lcm equals their product. For positive periods, `lcm_pos` gives positivity and `lcm_dvd_iff` characterizes common multiples.

The standard gcd recursion lemma introduced axioms. The pointwise proof uses Init’s fixpoint implementation directly and may need adjustment on a toolchain change.

**Verification.** All requested reader fixes were applied. The queued scratch build compiled the module and audited 12 public theorems with `unclean: []` and `with_axioms: {}`.
