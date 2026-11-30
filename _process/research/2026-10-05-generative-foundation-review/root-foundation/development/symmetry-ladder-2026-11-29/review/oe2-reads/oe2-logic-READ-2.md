# READ-2: PropModels.lean (row OE2, lane oe2-logic), recheck

Read only; nothing run. Compared PropModels.lean (590 lines), AxiomsPropModels.log (58 lines), READ-1.md.

Verdict: all seven READ-1 findings are answered rightly. No new defect of the kind "head claims a theorem the Lean lacks". Three low wording points remain; no stronger simple form within IPC2 was found missing.

## READ-1 findings, rechecked
1. "closed" removed (head 27-28, docstring 330-331): fixed, matches `eval_eq_top_of_derives`.
2. `fork_root_notMem_wem` (line 440) exists, is stated as in READ-1's fix, and the head (62-67) separates it from the register's relative clause, which stays recorded. Fixed.
3. Order of strength defined as no hypothesis < WEM < EM (head 47-49, docstring 177). Fixed (see low point B on the leftover phrasing).
4. `derives_em_of_dne` (199) and `ipc2_ladder` (185) exist and match their docstrings. Fixed.
5. `linear_eval_em_ne_top`, `linear_eval_dne_ne_top` are named theorems with the stated premises (m ≠ ⊥, m ≠ ⊤). Fixed.
6. Axiom paragraph (head 76-80) agrees with the log (checked line by line below). Fixed.
7. Glivenko wording, `not_derives_em` docstring, "either one of the two", "(argued, not in Lean)": all present. Fixed.

## New findings (all low)

A. Low. Head 55-57: "each theorem of item 3 is the propositional part of the register's model fact: no proof of the formula exists".
   Lean: item 3 also contains `not_derives_em`, `not_derives_dne_of_wem` and the ladder, which are not register facts; and (c), (d) are about `Derives [WEM] EM`, i.e. derivation from a hypothesis, not "a proof of the formula".
   Fix: "so each of `not_derives_wem`, `not_derives_nn_wem` and `not_derives_em_of_wem` is the propositional part of the register's model fact (the last one as underivability from the hypothesis WEM); the other theorems of item 3 are further IPC2 facts, not register entries."

B. Low. Head 47-49 and docstring 177: "no hypothesis < WEM < EM strictly in IPC2" repeats "strictly"/"in strength" and in 183 "The closed ladder" uses "closed", which the file elsewhere uses for closed formulas. Lean: `Derives [EM] WEM ∧ ¬Derives [WEM] EM ∧ ¬Derives [] WEM`.
   Fix: "In strength, no hypothesis < WEM < EM in IPC2: `EM ⊢ WEM`, `WEM ⊬ EM`, `⊬ WEM`" and "The complete ladder" for 183.

C. Low. Head 20-21: "the quantifier-free instance of ¬¬WEM *is* derivable". Lean: `derives_glivenko_wem_instance : ⊢ ¬¬(¬Q ∨ ¬¬Q)`, which is ¬¬ of the body of WEM at a free variable, not an instance of ¬¬WEM (¬¬WEM has the quantifier inside).
   Fix: "¬¬ of the body of WEM at a free variable is derivable".

## Checks that came out right
- Every name cited in the head exists in the file (fork_root_notMem_wem, not_derives_em, linear_eval_em_ne_top, linear_eval_dne_ne_top, derives_em_of_dne, ipc2_ladder included); none is cited from outside.
- Axioms: all 40 theorems, 14 defs, 3 inductives and the instance appear in the log (58 lines, 58 `#print axioms`). Definitions: none; `derives_*`, `wem_instance_ne_top`, `fork_le_root`, `forkL/R`, the partial order: propext only; `eval_rename`, `eval_subst`, `ctxVal_map_rename`: propext, Quot.sound; `soundness` and all countermodel theorems: all three. This is what the head says. No sorry, no added axiom in the file (grep).
- Soundness, substitution lemma and renaming lemma are complete; `allI` lifts the context, `allE` shifts down correctly.
- (a) not vacuous: three-point fork, join-irreducible top proved, two disjoint nonempty elements; WEM value is not top for every valuation; root not in the value.
- (b) value of WEM is ⊥ for every valuation in Opens ℝ; ¬¬⊥ = ⊥ ≠ ⊤; quantifier-free caveat correct.
- (c), (d): `Fin 3` meets the premises; EM and DNE both ≠ ⊤ for every valuation; ladder statement matches its docstring.
- "Not reached" is honest and precise: P3's first half and relative clause, R1's decided equality of every type, P4, soundness for Lean's type theory with propext and funext all stay recorded, and the head says IPC2 cannot state them.
- No stronger simple form within IPC2 found missing: consistency (`⊬ ⊥`) follows from `not_derives_wem` by ex falso; the three principles' relations are all stated.
