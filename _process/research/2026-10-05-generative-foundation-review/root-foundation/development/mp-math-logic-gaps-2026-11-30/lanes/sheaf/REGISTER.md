# Lane sheaf (row MP, lane 14): register

## What the lane proves

Gluing's parity obstruction generalizes to separable constraints over any commutative amounts. A witness is a list of contexts, each read through an additive map, that sends every listed claim's contributions to nothing but not the required totals. Such a witness excludes every context-free reading and every gluing world, and Gluing's Bell-type bounds `met_le` and `mixture_le` hold in this generality. Over a decided field, elimination makes weighted selections the only obstruction (`DiscreteField.noGlobal_iff`, `glues_iff`, 0 axioms). On the Mathlib side the same completeness holds over every field and, with readings into the fixed group `ZMod p`, over every group of prime exponent. Over an arbitrary abelian group the lane has only the cokernel restatement.

The sharp points:
- A summand of a total of nothing has an opposite. So a reading reached by one exchange defeats every witness, with no cancellation assumed, and the strongly contextual four-cycle has no separable witness over any commutative monoid.
- Witnesses made of selections read as themselves miss the Klein four-group system and `x + x = 1` over the integers.
- With a constant offset (`1 = 2`) no witness contradicts at all, so additivity is the premise of every completeness law.

## Modules and counts

| Module | Theorems | Build |
|---|---|---|
| `overlay/Becoming/LinearGluing.lean` | 29 | core run 24: `unclean []`, `with_axioms {}` |
| `overlay/Becoming/FieldElimination.lean` | 15 | core run 24: `unclean []`, `with_axioms {}` |
| `overlay/Becoming/LinearGluingCases.lean` | 59 | core run 24: `unclean []`, `with_axioms {}` |
| `DualGluing.lean` (Mathlib side) | 8 | runs 22 and 23 with `lake +leanprover/lean4:v4.30.0-rc2 env lean`: exit 0, no messages; `#print axioms` run on six of the eight (only the three standard axioms); `totals_apply` and `values_apply`, both `rfl`, not audited |

That is 111 theorems in all. Only focused builds ran. The full suite, the core run and the gate were deliberately not run.

## What this pass changed

- **N1.** `noGlobal_iff_additive_witness` is retold as the cokernel restatement, in the file title, its docstring, and the LinearGluing and FieldElimination docstrings. Pushed further: `DualGluing.noGlobal_iff_prime_witness` gives a fixed witness group, `ZMod p`. `noGlobal_iff_two_witness` is now its case `p = 2`.
- **N2.** The cyclic-group reading now names the additivity premise. Added `Offset.noGlobal` and `Offset.no_witness`: the `1 = 2` system has no context-free reading, yet no witness contradicts it. The four-cycle telling now says that its failure is not an offset's.
- **N3.** Added the integer companion: `DoubleOne.intAmounts`, `iparity_add`, `intReading`, `int_parity_contradicts`, `int_noGlobal` and `int_no_selection_witness`. The whole-number docstring now says that it mostly records that whole numbers have no opposites.
- **N4.** The Klein sentences in `DualGluing` are all stated as a reading.
- **N5.** "four contexts" is corrected to "five contexts".
- **N6.** The six local `Bool` helpers are deleted. The lane uses Lean's own `Bool.or_assoc`, `or_comm`, `or_not_self`, `not_or_self`, `and_not_self` and `not_and_self` (0 axioms, runs 21 and 24). The stock's copies are cited.
- **N7.** The sentence on `Weights.sum_comm` and `totalOf_swap` is marked as a reading.
- **N8.** The receipts were rerun with the named toolchain.

## Owed

**Payload status (30 November, after the folds):** items 1 and 2 are done on the payload branch: Gluing's parity laws and `World.conserves_difunctional` keep their statements and are proved as calls of the general laws; the Boolean bridge moved into `Gluing`, and the `_of_linear`, `_of_field` and `_of_exchange` copies were deleted. The two-valued elimination steps left in `Gluing` are listed in its header as called by no law; deleting them is the integrator's at landing (INSTALL.md).

| # | Edit owed | Owner |
|---|---|---|
| 1 | **Rewire Gluing (F3).** Details below the table. | Integrator, at row MP's landing |
| 2 | **Rewire WorldRepresentation (F3).** Details below the table. | Integrator, at row MP's landing |
| 3 | **Universe-polymorphic `totalOf`.** Details below the table. | Owners of InAmounts and HistorySums, at landing |
| 4 | **Fixed-group completeness over every abelian group (F2).** Details below the table. | Row MP follow-up, after a pin bump |
| 5 | **Bridge from the core to the Mathlib side.** Details below the table. | Row MP, after `LinearGluing` lands |
| 6 | **Vector-valued rows.** Details below the table. | Row MP, later |
| 7 | **`WeightedCourses.Potential` → `LinearGluing` bridge** (SY register G66): makes `Potential.cycle` and the abelian case of `no_potential_of_cycle` calls of `LinearSystem.contradicts_noGlobal`. It needs `Distinct xs` and that every step is listed. | Row SY, after both trees land |
| 8 | **Stock `Bool` duplicates.** `CoreHelpers.bool_or_assoc`, `SharedCodes.TwoFormations.bor_comm` and `Limit.Sequences.or_not_self` restate Lean's `Bool.or_assoc`, `Bool.or_comm` and `Bool.or_not_self`. Point their users to Lean's lemmas and delete the copies. | Owners of those modules (a note, not this lane's) |

1. **Rewire Gluing (F3).**
   - In `Becoming/Gluing.lean`, add `import Becoming.LinearGluing` and `import Becoming.FieldElimination`. Gluing is not in the import closure of either, so there is no cycle.
   - Move these declarations from `LinearGluingCases` into it: `boolField`, `boolAmounts`, `totalOf_bool`, `decide_eq_not_addParity`, `and_true_eq`, `ParitySystem.toLinear`, `toLinear_value`, `toLinear_support`, `toLinear_met`, `selection`, `toLinear_contradicts`, `trueEntries`, `trueEntries_sum` and `trueEntries_sub`.
   - Make the bodies of `ParitySystem.contradicts_noGlobal`, `met_le`, `mixture_le` and `global_or_contradicts` those of `contradicts_noGlobal_of_linear`, `met_le_of_linear`, `mixture_le_of_linear` and `global_or_contradicts_of_field`. Then delete those four.
   - Gluing's own elimination (`ParityConstraint.eliminate`, `met_after`, `pull_back` and `met_or_contradicts`) may then be retired if nothing else uses it.
   - `ContextualRuns` and `ParityReadings` call Gluing's laws, so they inherit the general ones with no further edit.
2. **Rewire WorldRepresentation (F3).**
   - In `Becoming/WorldRepresentation.lean`, add `import Becoming.LinearGluing`. There is no cycle.
   - Make the body of `World.conserves_difunctional` that of `World.conserves_difunctional_of_exchange`, then delete the latter.
3. **Universe-polymorphic `totalOf`.**
   - In `Becoming/InAmounts.lean`, generalize `X : Type` to `X : Type u` in `Amounts.totalOf` and its laws: `totalOf_congr`, `totalOf_add`, `totalOf_zero` and `totalOf_swap`.
   - Then prove `Weights.sum_comm` (`HistorySums`) by `Weights.totalOf_amounts` and `Amounts.totalOf_swap`.
4. **Fixed-group completeness over every abelian group (F2).**
   - State `DualGluing.noGlobal_iff_character_witness`. Its witness is `χ : K → M →+ AddCircle (1 : ℚ)` (or `CharacterModule M`), with the same annihilation and separation clauses as `noGlobal_iff_prime_witness`.
   - Proof: `noGlobal_iff_additive_witness`, then `CharacterModule.exists_character_apply_ne_zero_of_ne_zero` on the cokernel class of `target`.
   - This is blocked until `Mathlib.Algebra.Module.CharacterModule` and `Mathlib.Algebra.Module.Injective` are built at the pin.
5. **Bridge from the core to the Mathlib side.**
   - For a `LinearSystem` with finite `K` and `C`, its claims listed once, and an `AddCommGroup` structure that agrees with its `Amounts`, prove that `LinearSystem.Contradicts` of a witness that lists each context once matches the `DualGluing` witness.
   - Then the Klein system is an instance of `noGlobal_iff_two_witness` over `ZMod 2 × ZMod 2`.
6. **Vector-valued rows.** Extend `DiscreteField.met_or_contradicts` to contributions that are linear maps rather than scalar coefficients.

Deferred:
- The lister (run 15) was not rerun for the ten core theorems and `noGlobal_iff_prime_witness` added in this pass. Each of `int_noGlobal` and `Offset.no_witness` is a direct term, written in the file.
- `Amounts.unordered` is a device. The owners may prefer a minimal additive object.
