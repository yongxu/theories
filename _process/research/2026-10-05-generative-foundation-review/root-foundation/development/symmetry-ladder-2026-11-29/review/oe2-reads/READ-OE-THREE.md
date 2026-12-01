# Recheck of ParityChoice, LazyScalarWall, GramEquiv (read only; nothing run)

Stored copies read: joined-9/symmetry-ladder/{ParityChoice,LazyScalarWall,GramEquiv}.lean.txt (line numbers below are those of the .txt files). Imports read: WeightedCourses.lean 3380-3521, PeripheralSpectrum.lean (lazy section, stableStar theorems), KrausFreedom.lean. Register: REGISTER-SIX P1, H2, K2. First-round findings: READ-OE.md.

Result: no false theorem, no hidden premise, no wrong "no axiom". Four wording findings, all in ParityChoice (one medium, three low), and three nits in the other two files.

## Findings, by severity

### 1. MEDIUM. ParityChoice, "tells apart" read as an existence claim the Lean does not state
- Lines 11, 23-25, 55-60 (title of `separating_of_wem_of_uniqueChoice`, and "i.e. some map tells them apart"), also 81-85 and 96-98 through "the separation principle".
- Sentences: head line 11 "the separation principle (distinct points are told apart by some map to `Bool`)"; line 58-59 "then no map ... is false, i.e. some map tells them apart".
- Lean: the conclusion is `¬ ∀ e : C → Bool, e x = e y`, and the separation principle everywhere in the file (and in PAR's `distinct_form_of_separated`) is `∀ C x y, ¬ x = y → ¬ ∀ e : C → Bool, e x = e y`. Without choice and without excluded middle, `¬ ∀ e, e x = e y` does not give `∃ e, e x ≠ e y`. The proof does build such an `e` (`ex`, `ey`), but the theorem statement does not expose it. The file's own thesis is the choice-free fragment, so the gap matters.
- Fix (wording): line 11 -> "the separation principle in the form `¬ x = y → ¬ ∀ e : C → Bool, e x = e y` (no two different points take the same value at every map to `Bool`)"; lines 55-60 -> replace "i.e. some map tells them apart" by "(the proof builds the map: it sends `x` to `true` and `y` to `false`)".
- Fix (theorem, pushes the Lean to the end): add and use
  `theorem exists_separating_of_wem_of_uniqueChoice (uc : UniqueChoiceBool) {C : Type} {x : C} (wem : ∀ z : C, ¬ z = x ∨ ¬ ¬ z = x) {y : C} (ne : ¬ x = y) : ∃ e : C → Bool, e x = true ∧ e y = false`
  (the body is the existing `match`, returning `⟨e, ex, ey⟩`), and define `separating_of_wem_of_uniqueChoice` from it by `fun all => let ⟨e, ex, ey⟩ := ... ; Bool.noConfusion (ex.symm.trans ((all e).trans ey))`. Then the iff can also be stated with `∃ e, e x ≠ e y` on the right, still no axiom.

### 2. LOW. ParityChoice, the odd clause (lines 57-59) does not parse as the Lean
- Sentence: "then no map `e : C → Bool` takes one value at `x` and `y` is false".
- Lean: the conclusion is `¬ ∀ e : C → Bool, e x = e y`. The sentence as written reads "no map takes one value at x" (false for every constant map) plus a dangling "and `y` is false". It is wrong as English, though the "i.e." after it points to the intended reading.
- Fix, exact: "then it is not the case that every map `e : C → Bool` takes the same value at `x` and at `y`; the relation ... holds of exactly one value at each `z`, and its function sends `x` to `true` and `y` to `false`."

### 3. LOW. ParityChoice, head line 15-17 still says "in Lean's logic"
- Sentence: "weak excluded middle gives no `Bool`-valued separating map in Lean's logic". Lines 32-36 of the same head say that with `Classical.choice` weak excluded middle, unique choice and separation are all theorems; so in Lean with its classical axiom the sentence is false. The first round asked for "the choice-free fragment"; it was applied at lines 32-44 and in the last docstring but not here. (The register's P1 "Why not built" has the same words.)
- Fix, exact: "The register records that, in the choice-free fragment, weak excluded middle gives no `Bool`-valued separating map, since a `Prop` disjunction does not eliminate into `Bool` and there is no unique choice."

### 4. LOW. ParityChoice, lines 38-40: "such as" understates what any such model must be
- Sentence: "a model ... in which the form holds and some two different points are inseparable, such as one where weak excluded middle holds and unique choice into `Bool` fails."
- Lean: given `fe`, `distinct_form_gives_wem` and `separating_of_wem_of_uniqueChoice` force this: in any model with `fe` where the form holds and `x ≠ y` are inseparable, weak excluded middle holds (at least at the propositions `z = x`) and unique choice into `Bool` fails. It is a necessary shape, not an example.
- Fix, exact: "...inseparable. Given `fe`, any such model has weak excluded middle at the propositions `z = x` and fails unique choice into `Bool`, by `distinct_form_gives_wem` and `separating_of_wem_of_uniqueChoice`; and it must satisfy `fe`."

### 5. NIT. LazyScalarWall, head item 6 (lines 28-29)
- Sentence: "the converse, stated over all channels on `Fin 3` with index type `Fin 3 × Fin 3` and the premise `DualFaithful`, is false."
- Lean (`spectrum_stableStar_eq_not_mul_closed`, line 263): premises `DualFaithful Φ` and the spectrum equality; conclusion peripheral part closed under products. The head names one premise; the theorem's own docstring (259-262) is exact.
- Fix: "the converse (premises `DualFaithful` and equal spectra, conclusion a product-closed peripheral part), over all channels on `Fin 3` with index type `Fin 3 × Fin 3`, is false."

### 6. NIT. LazyScalarWall, `lazy_eq_one_of_eigen` docstring (line 153)
- "`μ ≠ 1/2` gives `A 1 1 = 0`": the reason (`‖μ‖ = 1`, the Lean's `hμh`) is not given. Fix: "`μ ≠ 1/2` (as `‖μ‖ = 1`) gives `A 1 1 = 0`".

### 7. NIT. GramEquiv, head item 4 (lines 32-34)
- "no linear isometry equivalence carries one to the other". Lean: `¬ ∃ W, ∀ r, W (e (r+1)) = e r`. Fix: "no linear isometry equivalence carries each `e (n + 1)` to `e n`" (as the wall's own docstring, lines 132-135, says). Equivalent in the reverse direction by `W.symm`, but the Lean states one direction.

## Checks that came out right

First-round findings (READ-OE):
- ParityChoice: "Lean's logic" -> "the choice-free fragment" applied in head 32-44 and the iff docstring (except finding 3). `fe` provable from `funext fun a => (na a).elim`, cost `Quot.sound` via `funext`: correct, and kept as premise. Weaker premise in reach: done; `wem` is now `∀ z : C, ¬ z = x ∨ ¬ ¬ z = x`, used once, at `wem z` (diff v1 -> now: only that line and the call site changed).
- DecayIdeal-group findings that touch the other two files: "it can fail" is in GramEquiv line 47; "every channel" is gone (`spectrum_stableStar_eq_not_mul_closed` states `Fin 3`, index `Fin 3 × Fin 3`, `DualFaithful`); the old `example` is named (`spectrum_stableStar_eq_not_mul_closed`, `linearIsometryEquiv_l2_wall`); two forms in reach for K2 present (`_of_finite`, `_of_finiteDimensional`).

ParityChoice:
- `separating_of_wem_of_uniqueChoice`: premise is exactly weak excluded middle at `z = x` (`∀ z, ¬ z = x ∨ ¬ ¬ z = x`), "weaker than weak excluded middle" true. Proof checked by hand: uniqueness in both branches (`nn n`), `ex` (`n rfl`), `ey` (`nn fun h => ne h.symm`), final `Bool.noConfusion` all go through.
- `distinct_form_gives_separated_of_uniqueChoice`: `fun z => distinct_form_gives_wem fe h ne all (z = _)` instantiates `∀ Q` at `z = x`; docstring right, "with `fe`" right.
- `distinct_form_iff_separated_of_uniqueChoice`: end form of register P1 plus `uc`; `distinct_form_of_separated` has no premise (WeightedCourses 3452-3460), so the iff is as docstringed.
- `UniqueChoiceBool` docstring matches the Lean (`C : Type`, exactly-one hypothesis, `∃ e, ∀ z, R z (e z)`); "classically it holds" true.
- Head 32-37: with `Classical.choice` unique choice into `Bool`, weak excluded middle and separation are all theorems, so the iff is trivial: true.
- "No axiom": ParityChoiceAxioms.log lists exactly the four declarations (one `def`, three theorems; RESULT.md "3 | 1 | none") and all say "does not depend on any axioms"; imported `distinct_form_gives_wem` and `distinct_form_of_separated` are covered through the dependency. Log and file both dated 1 Dec 01:26.
- Cited names exist in WeightedCourses: `ParitySystem`, `Distinct`, `EvenClosed`, `addParity`, `distinct_form_gives_wem`, `distinct_form_of_separated`, `distinct_form_gives_separated_of_not_wem`.

LazyScalarWall:
- End form `lazy_stable_scalar_wall` is identical to register H2's; head and docstring say "converse" correctly (premises `DualFaithful` + spectrum equality, conclusion product-closed).
- Chain `!![1,0,0;1/4,1/2,1/4;0,0,1]` equals `lazyGambler`; `lazy_faithful`, `lazy_gap_zero_diag` (had only `s 0 0 = s 2 2`), `lazy_adjoint_corner`, `lazy_peripheral_not_mul_closed`, `classical_adjoint_apply`, `stableStar_star_automorphism_of_dualFaithful` (its last conjunct is the spectrum inclusion cited), `spectrum_stableStar_eq_of_dualFaithful_of_mul_closed` (premises as the head says) all exist and state what is cited.
- `lazy_gap_zero_iff` docstring: the five positive steps and the columns/diagonal equalities it lists match the proof (`e10..e22`); "No premise" right. `entry_of_mul_single_eq`, `lazy_kraus` (rfl, `single j i`), `lazy_mem_stable_iff`, the two `⊥` theorems, `lazy_peripheral_spectrum`, `lazy_spectrum_stableStar`: docstrings no wider than the Lean.
- Walls cited for what they state (`lazy_peripheral_not_mul_closed` is `¬ ∀`, docstring says "need not").
- Axiom log: 14 declarations = 14 theorems in the file, all [propext, Classical.choice, Quot.sound]; no sentence in the file claims freedom from them.

GramEquiv:
- End form equals register K2's, over any `RCLike 𝕜`, `V` not assumed complete; head's "No completeness" argument (finite-dimensional `S` is complete) is what the proof uses (`FiniteDimensional.complete`).
- KrausFreedom's `exists_linearIsometry_iff_inner_eq_of_span` and `exists_linearIsometryEquiv_iff_inner_eq` are quoted exactly as stated; `_of_finiteDimensional` has the identical statement to the latter; `_of_finite` is the span case (`Finite R`).
- Construction sentences (map `v ↦ E (P v) + (v - P v)`, norm by orthogonality, preimage `E⁻¹ (P v) + (v - P v)`) match `hnorm`, `hsurj`.
- Wall: `linearIsometryEquiv_l2_wall` follows `linearIsometry_l2_wall` via `W.toLinearIsometry`, as cited; "can fail" is the right strength.
- Axiom log: 4 declarations, 4 listed.
