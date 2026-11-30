# Read 2 of ParityModel.lean (row OE2, P1's open half). Read only; nothing run.

Verdict: the file's verdict (open, reduced given pe and fe to WemChoice, model argued only) is right. I found no false theorem, no hidden axiom, no sorry. All eight READ-1 findings were answered rightly (checked below). What remains: one end in reach that the head calls "not settled" (pe can be replaced by Quot.sound), one overstated sentence about unique choice making "a map outside" a class, and a few loose phrases.

## Findings (ranked)

1. MEDIUM, lines 69-73, 498-505 (docstring of wemChoice_of_open_half), 185-186 (verdict): "whether pe can be dropped is not settled here / no pe-free route".
   Lean states: wemChoice_of_open_half takes pe as a premise. An end is in reach. Take the quotient `Q := Quotient (⟨Iff, iff_equivalence⟩ : Setoid Prop)`, x := ⟦False⟧, y := ⟦True⟧. `¬ x = y` by `Quotient.exact` (so `False ↔ True`). The separation principle then gives `¬ ∀ e : Q → Bool, e x = e y`. For `e` with `e x ≠ e y`, set `d P := addParity (e ⟦¬¬P⟧) (e x)`. `Quotient.sound` gives `⟦¬¬P⟧ = ⟦False⟧` where `¬ P` and `= ⟦True⟧` where `¬¬P`, which is exactly what pe was used for in wemBool_of_separating. So the separation principle gives `¬¬WemBool` using only `Quot.sound` (a core axiom, available in the choice-free fragment; assemblies have quotients), and no `propext`. I have not run this. Also `fe` is a theorem of Lean core from `Quot.sound` (`funext`), so both premises pe and fe of open_half_iff_wemChoice are dischargeable by `Quot.sound` alone.
   Fix: add `theorem nn_wemBool_of_separated_quot (sep : SeparationPrinciple) : ¬ ¬ WemBool` (axioms: `Quot.sound` only), then `wemChoice_of_open_half'` with no pe, and `open_half_iff_wemChoice'` with no premises at all. Reword the head: "pe is replaced by quotient soundness (`Quot.sound`); no propext is needed" and delete "not settled". If the file's rule is "no axiom at all", state the quotient version with the premise `qs : ∀ a b : Prop, (a ↔ b) → (Quot.mk (fun _ _ : Prop => True) ...)`, or simply allow the one axiom `Quot.sound` as the brief permits. If it holds, the head should also say that the assemblies model validates it, so it does not move the verdict.

2. LOW-MEDIUM, lines 150-153 (head) and docstring of not_all_admissible_of_uniqueChoice (about line 1236): "Unique choice into Bool makes a map outside any class that leaves two different points inseparable" and "unique choice makes a map that separates the two points, and that map is not in the class".
   Lean states: `¬ ∀ e : C → Bool, Adm e`, via ParityChoice's `separating_of_wem_of_uniqueChoice`, whose conclusion is `¬ ∀ e, e x = e y`. A negated universal is not "a map outside the class". The proof inside ParityChoice does build `e` with `e x = true`, `e y = false`, but the statement does not expose it.
   Fix: either reword to "refutes that every assignment is admissible", or push to the end:
   `theorem exists_not_admissible_of_uniqueChoice (uc : UniqueChoiceBool) (wem : Wem) {C} {Adm : (C → Bool) → Prop} {x y : C} (ne : ¬ x = y) (all : ∀ e, Adm e → e x = e y) : ∃ e : C → Bool, ¬ Adm e`
   (needs weak excluded middle only at the propositions `z = x`; from `uc` at `WemRel`-style relation: `e x = true`, `e y = false`, so `¬ Adm e`). The head sentence is then a theorem.

3. LOW, lines 1-2 (title) and head line 33-34: "P1's open half is one instance of unique choice, double-negated".
   Lean states: given pe and fe, `(DistinctForm → SeparationPrinciple) ↔ WemChoice` and `WemChoice ↔ ¬¬UniqueChoiceWem`; no single theorem states the composite, and the title drops the premises.
   Fix: add `theorem open_half_iff_nn_uniqueChoiceWem (pe) (fe) : (DistinctForm → SeparationPrinciple) ↔ ¬ ¬ UniqueChoiceWem := (open_half_iff_wemChoice pe fe).trans wemChoice_iff_nn_uniqueChoiceWem`, and title "Given pe and fe, P1's open half is one instance of unique choice into Bool, double-negated". (After finding 1, the premises go.)

4. LOW, lines 177-178 (head, "for the family of all assignments such points exist exactly where the separation principle fails") and docstring of adm_open_half_fails ("for it such points exist exactly where the separation principle fails").
   Lean states: `separated_iff_insep : Sep ↔ ∀ C x y, Insep x y → ¬¬ x = y`, with `admSeparation_all_iff`. Existing two different inseparable points refutes Sep; the converse (not Sep gives such points) is a classical step, since `¬ ∀ ..` is not `∃ ..`.
   Fix: "such points exist only where the separation principle fails (and, classically, exactly there)".

5. LOW, head lines 191-193 (verdict, "In Lean it is reduced, given pe and fe...") vs head line 150: "by part 1 one instance of it, double-negated, is what the open half is" omits "given pe and fe". Fix: add the premises, or after finding 1 say "given nothing beyond Quot.sound".

6. NIT, docstring of insep_largest: "the largest family of relations that every map preserves and that is equality on Bool". The hypothesis is only `Rel Bool a b → a = b` (contained in equality), not equality. Harmless, but "contained in equality on Bool" is exact; Insep is such a family and equals equality (`insep_bool`).

7. NIT, docstring of relSeparated_prop_fails: "This is the structure the assembly model puts on Prop." The head says the relation rendering does not model assemblies in general; at Prop alone it is the right shape. Fix: "at Prop, this is the shape of the assembly model's realizable maps (constant)".

## READ-1 findings, answered rightly?
1 Form/Wem: yes (nn_wem_of_distinctForm cited, stable_iff, nn iffs, separated_gives_wem_of_distinctForm_iff_wem). 2 part 2 overclaim: yes (three limits are theorems: relSeparated_bool_fails, faithful_family_not_sep, separated_iff_faithful_families; "indicates, does not prove"). 3 general Adm: yes (adm_form_gives_de_morgan, AdmBoolean/AdmTagging, adm_open_half_iff, adm_end_form_iff; no stray relation-only claim). 4 WemChoice instance: yes, now an iff (wem_gives_wemBool_iff_uniqueChoiceWem, wemChoice_iff_nn_uniqueChoiceWem). 5 pe/fe: yes, separated_of_nn_wemBool needs none, open_half_of_wemChoice fe only, wemChoice_of_open_half pe only. 6 loose phrases: yes (RelClosure theorem, relTwoForm_of_relSeparated). 7 flat "has no proof": yes ("if the model is sound"). 8 line 22: yes.

## Checks that came out right
- Axioms: 125 names in AxiomsParityModel.lean equal the file's 124 theorem/def/structure names plus the inductive RelClosure; all 125 log lines say "does not depend on any axioms"; no sorry or native_decide; ParityModel.log empty, runs.log exit 0; the Axioms log (02:02:53) postdates the last edit (02:02:50).
- Part 1 statements and docstrings match: distinctForm_of_wem, open_half_iff_wem_gives_separated, nn_* iffs, WemBool/WemRel/UniqueChoiceWem iffs, open_half_iff_wemChoice, distinct_form_iff_separated_iff_wemChoice, p1_end_form_iff_wemChoice (the unfolded left side is the register's end form letter for letter), premises pe/fe named where used.
- separated_of_nn_wemBool needs no pe (proof checked by hand); separated_iff_prop_separated and wemBool_of_separating use pe as stated.
- Part 2: rel_even_of_unseparated, relEvenClosed_iff_two, relTwoForm_of_wem, threeCounted_not_relEvenClosed, relTwoForm_of_relSeparated, adm_form_gives_de_morgan, adm_distinct_form_gives_wem (tagging only, no Boolean closure), adm_open_half_iff, adm_end_form_iff, adm_open_half_fails agree with their docstrings; discrete, all-family and faithful versions are the original statements.
- P3 is cited as argued, not as proved; "not an independence proof" and "not a countermodel" are present and honest; the model argument (EM, every Prop-to-Bool map constant, pe, fe, WemChoice fails) and the coordinator's class argument check out as arguments.
- Not-reached list is honest and precise except that item 2 (pe) is reachable (finding 1).
