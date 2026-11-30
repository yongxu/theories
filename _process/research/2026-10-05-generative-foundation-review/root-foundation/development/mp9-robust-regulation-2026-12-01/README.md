# Row MP9: regulation under every coupling forces the internal model, and the universe clause settled

**Question.** Francis and Wonham's internal model principle says that a regulator which keeps working when the plant is perturbed must contain, in its feedback path, a model of the signals it rejects, once for each regulated output. Row MP8 had proved the principle only under exact regulation on one course, and had recorded two things as not proved: the principle under perturbation, and whether its equivalences hold for a controller in an arbitrary universe. Ren: "important, needs to be done" ([filed](../../../../../../sources/15-codex-theory-conversations/2026-12-01-what-is-not-proved-needs-to-be-done.md)).

**Result.** Both are proved, the first in an algebraic form, over any field and in discrete time. If a course with zero error exists for every way the exosystem enters the error, and the plant is nonresonant with the exosystem, then every polynomial that kills the controller's step kills the exosystem's, each eigenvalue of the exosystem is one of the controller's with the space of regulated outputs embedded in its eigenspace, and each observed motion of the exosystem sits in the controller once for each independent output. Where the loop is nonresonant with the exosystem, regulation under every coupling holds exactly when the controller *carries the internal model*, a property of the controller alone. For universes, the line is exact: the three equivalences of row MP8 hold for a controller space in a universe exactly where the field is small there. Proved in Lean 4 with Mathlib, on Lean's three standard axioms.

**How to check.** The files are `experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/RobustInternalModel.lean` (new) and `LinearInternalModel.lean` beside it; their checkers are `check_robust_internal_model.py` and `check_linear_internal_model.py`. This row compiled both, the second against the first, with warnings as errors, and audited their axioms ([build log](payload-build.log)); the periphery receipts are made by the train.

## 1. Regulation under every coupling (`RobustInternalModel`, 61 declarations)

The setting: a field `𝕜`; a plant `A`, `B`, `C`, a controller `F`, `G`, `K` and an exosystem step `S`, all linear, in discrete time; the exosystem enters the plant through a coupling `E` and the error through a coupling `D`, and these are what varies. A *regulated course* for `(E, D)` is a pair of linear maps `π`, `σ` from the exosystem's space to the plant's and the controller's on which the loop carries itself and the error is zero. A step `T` is *nonresonant* with `S` when some polynomial kills `T` and has a polynomial inverse at `S`; coprime annihilators give it, and in finite dimension coprime minimal polynomials. The controller *carries the internal model* of `S` when `σ∘S = F∘σ + G∘N` forces `N = 0`. The two records have the full statements: [necessity](record-necessity.json) and [equivalence](record-equivalence.json).

**What regulation forces** (the plant's coupling held fixed, every error coupling regulated, the plant nonresonant with `S`):
- every polynomial killing `F` kills `S` (`Y` nontrivial), so in finite dimension `minpoly S ∣ minpoly F` (`annihilator_transfer`, `minpoly_dvd`);
- at each eigenvalue of `S`, the output space embeds in `F`'s eigenspace, and the eigenvalue is `F`'s (`eigenspace_embedding`, `finrank_le_eigenspace`, `hasEigenvalue_of_regulates`);
- for `r` independent outputs and an observed (or finite-dimensional) cyclic part of the exosystem, `r` independent copies of that part sit in the controller (`cyclic_copies`, `finite_cyclic_copies`, `exists_observable_readout`);
- the same from every coupling into the plant where `C` is onto (`regulates_all_of_plant`); from one fixed plant coupling (`regulates_zero_of_fixed`); over the reals, from a nonempty open set of error couplings (`regulates_of_open_matrices`); the regulated couplings form a subspace (`regulable`, `regulates_of_span_eq_top`).
- On a regulated course the controller runs by itself and generates a reading of the exosystem (`RegulatedCourse.intertwines`, `RegulatedCourse.generates`).

**When a controller has it** (the loop nonresonant with `S`):
- every pair `(E, D)` is regulated exactly when the controller carries the model, and such a controller regulates with every plant whose loop with it is nonresonant (`regulates_all_iff_carries`, `CarriesInternalModel.regulates_plant`), through a Sylvester equation with exactly one solution (`Nonresonant.existsUnique_sylvester`);
- regulation holds exactly when the loop's witness polynomial, at the shift, kills the error of every run from every start (`regulates_iff_run_errors`, with `exists_run`, `IsRun.sub_course`, `RegulatedCourse.isRun`);
- carrying the model, with no nonresonance at all, transfers every controller annihilator to `S`, makes `G` injective, and rules out `F` nonresonant with `S` (`CarriesInternalModel.annihilator_transfer`, `.minpoly_dvd`, `.injective`, `.not_nonresonant`);
- a tap criterion and the companion copy, one per output coordinate, carry the model (`carries_of_taps`, `companion_carries`, `companion_scalar_copies`, `CarriesInternalModel.pullback`).

**Walls and a witness.** A plant that shares the exosystem's mode regulates by itself while the controller carries nothing (`resonant_plant_wall`); without `C` onto, plant couplings do not give error couplings (`unreachable_output_wall`); without loop nonresonance, carrying the model does not give regulation (`resonant_loop_wall`). A scalar loop through an integrator meets every premise at once (`integrator_loop`).

## 2. The universe clause (`LinearInternalModel`, 15 declarations added)

- Over a field not small in a universe, every vector space over it in that universe is a single point, and no controller there generates the signal of `observation_wall`'s exosystem; the three transfer tests hold there while observability fails (`subsingleton_of_not_small`, `not_small_not_generates`, and three walls). Such a field exists one universe up (`not_small_fractionRing`, `exists_field_not_small`, `exists_field_observation_wall`).
- The three equivalences hold for a controller space in any universe in which the field is small, and so in every universe at least the field's (`…_of_small`, `…_max`).
- For that exosystem, the first equivalence holds in a universe exactly when the field is small there (`small_iff_transfer_characterizes`).

The 60 earlier declarations keep their statements (compared as whole statement texts).

## 3. What stays unproved

- Francis and Wonham's theorem in its own setting: continuous time over the reals, a stable loop and the error dying away, perturbation of the plant's own maps in a neighbourhood. No theorem here relates decay of the error or stability to the algebraic statements; regulation here is the existence of a course with zero error.
- The premise that plant (or loop) and exosystem are nonresonant stands where their perturbations remove such a coincidence; nonresonance is not shown equivalent to the absence of a common eigenvalue.
- A synthesis theorem: a controller, for a prescribed plant, whose loop is nonresonant with the exosystem. Only one loop (the integrator) is exhibited.
- Algebraic multiplicity and invariant factors for an exosystem that is not cyclic.
- How a system comes to carry the model. Ren read the first premise as hope, "the cognition of this dynamics", and said it can be advanced ([filed](../../../../../../sources/15-codex-theory-conversations/2026-12-01-a-premise-as-hope.md)): a next row.

## 4. How it was made and checked

- Targets frozen on paper first ([BRIEF-U](BRIEF-U.md), [BRIEF-R](BRIEF-R.md), [BRIEF-R2](BRIEF-R2.md)). Two GPT Astra implementers through `cx`, high effort: lane U in two rounds ([its report](REPORT-U.md); the second round at [FIX-U](FIX-U.md)), lane R in three ([its report](REPORT-R.md); the third at [FIX-R](FIX-R.md)).
- This session rebuilt each round itself and compared statements; the final files compiled together, the robust module against the final linear one, with only the three standard axioms ([build log](payload-build.log)).
- Two independent Opus readers, neither of whom wrote the Lean ([READ.md](READ.md)): the first read lane R's first two rounds (nothing false; three joins stopping short, which became round three) and drafted the two records, the chapter paragraphs and the checker's scope text; the implementer read those drafts against its Lean and the drafter revised them. The second read lane U (nothing false; non-generation and the small-field forms stopping short, which became lane U's second round), the linear record's edit, the README section, and then the two records, finding sentences to fix in each; it confirmed the fixes.
- Not run, left to the train: the periphery checkers and their receipts, the record installation and re-pointing, the render, the gate, the Chinese editions.
