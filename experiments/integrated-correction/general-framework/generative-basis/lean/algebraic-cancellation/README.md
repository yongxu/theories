# AlgebraicCancellation (CB3)

Which features of a permutation sum survive row operations, restrictions on arithmetic circuits, and exchange of identical particles? The package uses Mathlib’s matrix determinant and permanent, a monotone arithmetic DAG, and a layered noncommutative ABP. The optical model evaluates collision-free transition amplitudes on normalized states. [English guide](../../../../../../theories/becoming/topics/ALGEBRAIC-CANCELLATION.md) · [中文全图](../../../../../../theories/becoming/topics/ALGEBRAIC-CANCELLATION.zh.md)

## Modules in build order

| Module | Theorems | Definitions¹ | Types | Headlines | Checked result |
| --- | --- | --- | --- | --- | --- |
| [ArithmeticCircuits](AlgebraicCancellation/ArithmeticCircuits.lean) | 13 | 12 | 3 | 11 | Row addition preserves the determinant. The all-ones permanent is $n!$. |
| [SignImpossibilityAndLowerBounds](AlgebraicCancellation/SignImpossibilityAndLowerBounds.lean) | 47 | 32 | 2 | 16 | Pólya scaling obstruction, Jerrum–Snir-style lower bound for total registers (inputs and constants included), Nisan layer and total-width bounds. |
| [BosonSamplingPermanent](AlgebraicCancellation/BosonSamplingPermanent.lean) | 17 | 8 | 0 | 9 | Unit normalization (`bosonicState_norm_one`, `fermionicState_norm_one`) and exchange symmetry (`bosonicState_exchange_symm`, `fermionicState_exchange_antisymm`) for every collision-free injection. Submatrix permanents and determinants give the transition amplitudes. At the Hadamard beamsplitter the induced channel preserves trace distance. |
| [AlgebraicBooleanFirewall](AlgebraicCancellation/AlgebraicBooleanFirewall.lean) | 6 | 6 | 4 | 6 | ParamIndep refutes universal evaluative entailment. ProjectionAudit rules out exact semantic classification from the machine view. |
| [AlgebraicCancellation](AlgebraicCancellation.lean) | 2 | 4 | 1 | 2 | The same observations admit opposite classifications of polynomial growth and of class equality in the model. |
| **Total** | 85 | 62 | 10 | 44 | 157 authored declarations and 22 named controls. |

¹ Includes abbreviations. Types count authored structures and inductives.

[HeadlineContracts.lean](HeadlineContracts.lean) pins the type of every headline with a direct, fully explicit theorem reference. It compiles separately against the five audited modules. The [receipt](algebraic-cancellation-verification.json) records each module’s imports and the axiom dependencies of every module-owned constant, including generated helpers.

Bürgisser (2000) gives the conditional implication from GRH and NP ⊈ P/poly to VP ≠ VNP over ℂ. The proof-record model addresses a different question. Two `FormalProofArtifact` records can share the statement and verdict label while only one satisfies `interpretedTruth`. [Bürgisser, *Cook’s versus Valiant’s hypothesis*](https://www.sciencedirect.com/science/article/pii/S0304397599001838)

## Reproduce locally

From this package directory, prepare the imported modules in the parent Lake workspace with the pinned toolchain and its installed packages.

```sh
(
  cd ..
  lake +"$(cat lean-toolchain)" build \
    +Becoming.FieldElimination +Becoming.FinitePrefixFirewall +Becoming.Kernel.FiniteCounting \
    +OperationalSpace.Models.QuantumL3 +QuantumMultiBody.OperationalBridge \
    +QuantumOperatorLayer +ProjectionAudit.Core
)
python3 -B -O check_algebraic_cancellation.py
python3 -B -O check_algebraic_cancellation.py --check-only
```

The [checker](check_algebraic_cancellation.py) obtains `LEAN_PATH` from Lake, prepends a fresh temporary directory, and builds the five module snapshots there with `lean -j2 -DwarningAsError=true`. It checks the transitive import closure for `UniversalKernel`, audits each module-owned constant for forbidden flags and axioms, and inspects each theorem’s elaborated proof. A propositional argument must occur syntactically in the proof body or in the type of another argument. This test records occurrence, which does not establish logical necessity. The allowed axioms are `Classical.choice`, `Quot.sound` and `propext`.

The [control suite](test_algebraic_cancellation_tampers.py) exercises the source scanner, compiler diagnostics, kernel audit, contract types and receipt validation. Each mathematical control compiles a refutation, appends a purported proof of the same false claim, and requires Lean’s error to occur there with the expected diagnostic. The DAG and word control evaluates a shared register with a dead product and a zero constant, then checks both noncommutative coefficients before and after reversing a word. The system-law control checks the concrete system law at dimension three and the Hadamard beamsplitter, then varies each coordinate separately.

A full pass requires exit 0, `status = passed`, and all three flags `tampers_checked`, `headline_contracts_verified`, and `frozen_paths_checked_untouched`. The read-only `--check-only` mode checks the current source and checker digests, recorded header imports and build order, authored declarations and kinds, generated-constant counts and digests, per-constant axioms and their module unions, the aggregate audit digest, full control results and frozen paths. Replaying the Lean kernel requires the full command. For a faster compile and audit, `--skip-tampers` writes a partial receipt with `tampers_checked = false`. Running the default command restores full evidence. The frozen gate checks protected upstream paths for changes from the merge base with `main` to `HEAD` and for staged, unstaged or untracked changes. It adds `lakefile.toml` and `periphery-manifest.json` only on a named feature branch whose tip differs from `main`. Both verification modes run these Git reads with optional locks disabled.
