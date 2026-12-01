The revision is ready: all six findings are handled, and every new piece I read is true as stated with its premises visible. As before, I read without building, so I am relying on the report for the compile results: 50 theorems (my count of the file agrees), no axioms, no warnings.

**1. The six findings**

1. Separation to its end: handled. `separating_decides_mutual` decides mutual reach with no list and no decision. `separating_iff_decided_mutual` is the exact iff on listed configurations. The gap between a decision and its `Prop` form is stated in the module header.
2. The bound: handled by `bits_lt_pow` and `reachCode_lt_pow`.
3. The unused triangle law: handled. The chains are restated over a bare `d`, `refl` is a premise only where it is used, the `quasi_*` theorems give the `QuasiDist` cases, and `zero_le_needed` is the wall.
4. The header's account of Conley: handled. The intersection over ε > 0 is now called the usual definition, with `< ε`. Conley's theorem is now the existence of a complete Lyapunov function. The `≤ ε` sentence is kept.
5. The `reachCode_along` docstring: handled. It now says "the same argument as `reach_along`", not that it is `reach_along`.
6. The witness and the exact theorems: handled. `line_exact` and `exact_at_zero` really call `exact_law_split` and `quasi_exact_law_separate`. The `law_not_returns` docstring now says what its proof uses.

**2. The new pieces**

- **`separating_decides`:** true. Its proof cases on `Nat.decEq (V x) (V y)`. It needs no list and no decision, as the docstring says.
- **`separatingDecidable`:** sound. It is `decidable_of_iff` on `Nat` equality, so no equality on `S` is used.
- **`decide_congr'`:** sound. It matches the two decisions by cases.
- **`classCode` and `classCode_separates`:** true, and the proofs check out.
  - From equal codes to `R x y`: `bits_agree` at `y` gives `decide (R x y) = decide (R y y)`, and the latter is true by `refl`. Only `refl` is used in this direction.
  - Back: `trans (symm related) h` and `trans related h` give the agreement at every `z`, and `bits_congr` finishes.
  - No decided equality is used. The section `Calibration` declares only `{S : Type u}`, and the `[DecidableEq S]` of `Separation` ends with that section.
- **`separating_iff_decided`:** true. It really needs no decided equality.
  - The forward direction uses only `Nat.decEq`. The backward direction uses the given decision, `bits_agree` and `bits_congr`, none of which needs equality on `S`. The list is used only backward, as the docstring says.
  - The right side, `Nonempty (∀ x y, Decidable (R x y))`, is stated honestly. Without `Classical.choice` it is stronger than `∀ x y, R x y ∨ ¬ R x y`. Getting the decision function from the `∨` would need unique choice from `Prop` into `Type`, which the core does not have.
  - The backward direction cannot be done from the `∨` by an easy route either. Proving the `Prop` goal `∃ V` would allow casing on each `∨`. But computing `V x` for an arbitrary `x` needs the truth of `R x a_i` as data, and a list of `S` does not give that.
  - So "the decision suffices, its `Prop` form is necessary, and whether the `Prop` form suffices is not settled" is accurate, and parallel to the gap `ConleySplit` leaves.
  - One small optional point: the theorem's own docstring says "decided" without "as data". The module header carries the distinction, so this is not blocking.
- **`separating_decides_mutual` and `separating_iff_decided_mutual`:** true. Both are direct cases at mutual reach, and the reflexivity, symmetry and transitivity of mutual reach are proved inline correctly. "No decided equality and no decided steps" is accurate. They are thin, but they carry the calibration, which the brief asked for. The sentence "`reach_separate` meets the decision through decided equality and decided steps" is a pointer, not a theorem. That is acceptable.
  - An optional end form: a separating reading forces `R` to be an equivalence, so `(∃ V, …) ↔ (R is an equivalence ∧ Nonempty decision)` would drop the premises of reflexivity, symmetry and transitivity.
- **`bits_lt_pow` and `reachCode_lt_pow`:** true.
  - The induction step is sound: `cond ≤ 1`, then `1 + 2b < 2(b + 1) ≤ 2·2^n`.
  - `h4` relies on `2^(n+1)` unfolding definitionally to `(0 + 2^n) + 2^n`. Whether that holds is for the build to settle, and the statement is true either way.
  - The bound needs neither the process nor any decision, which is right for a bound on bits.
- **The chains over a bare `d`:** true.
  - `chainProcess M T d ε` assumes nothing of `d`. `chain_separate` and the three monotonicity theorems use only `M.le_trans`.
  - `law_step_chain`, `law_reach_chain`, `returns_chain_returns`, `chain_step_iff_law`, `chain_reach_iff_law`, `exact_law_split` and `exact_law_separate` carry `refl : ∀ x, d x x = M.zero` visibly.
  - `refl` is genuinely used, at `T x`, in the law-to-chain direction. The docstrings match.
- **`quasi_returns_chain_returns` and `quasi_exact_law_separate`:** true, one-line instances at `D.refl`. "Whose triangle law is not used" is accurate.
- **`line_exact`:** true. The off-diagonal distances are 1 or 2, and the type matches the `exact` premise at `natOrderedScale`.
- **`exact_at_zero`:** true and a genuine test. At 0 the count goes from 3 to 2 and the code from 7 to 6. Both come through the exact theorems with `law_not_returns`, not by `decide`.
- **`reversedScale`:** a valid `OrderedScale`.
  - `le a b := b ≤ a`, and `le_trans` composes correctly as `Nat.le_trans h2 h1`.
  - `add_le_add` gives `b + d ≤ a + c` from `b ≤ a` and `d ≤ c`, which is correct.
  - Zero is the top of this order. The docstring's "zero is not least" is right.
- **`zero_le_needed`:** a true wall that meets the other premise.
  - `dist x x = 0` holds, and `¬ (1 ≤ 0)` holds.
  - The law step `a ↦ b` holds by `rfl`.
  - The chain step at 1 would need `reversedScale.le (dist b b) 1`, that is `1 ≤ 0`, which is false.
  - So `zero_le` is needed in `law_step_chain`, as its docstring says.

New problems found: none at medium or high. Two low, optional items: the "decided as data" wording in the `separating_iff_decided` docstring, and the equivalence-free end form above.

**3. A telling for a reader of the map**

On a process whose configurations are all listed, with equality and steps decided, the module gives a reading into `Nat`: the sum of `2^i` over the list places that a configuration reaches. This reading never rises along a step and falls exactly on the steps that cannot be undone. It takes equal values exactly where two configurations reach each other, and it stays below `2^(length of the list)`. Such a separating reading is itself a decision of mutual reach. On a listed type, one exists exactly when mutual reach is decided as data; whether a merely `Prop`-level decision would be enough stays open. For a law `T`, a distance `d` and a resolution `ε`, stepping to anything within `ε` of `T x` (with `≤`, not the usual `<`) has the same split at every `ε`. Reach and return grow as `ε` coarsens, and with `d x x = 0` and `0 ≤ ε` every return under `T` is a return at `ε`. Where `d x y ≤ ε` forces `x = y`, the readings at `ε` are exactly `law_split`'s readings for `T`, while a three-point line shows a return at `ε = 1` that is not a return at `ε = 0`. The ε → 0 limit, Conley's theorem on compact spaces, and attractor–repeller pairs are not proved.

**4. Verdict**

Ready. Nothing blocks it; the two low items above are optional.
