# Lane MQ4 (last fix-and-push round, BRIEF-10): report

AI-written, 30 November 2026. Saved by the coordinating session from the lane's final message (the harness refuses report files from subagents). Work copy `lanes/MQ4/joined/`; edited `symmetry-ladder/{KrausConserved,SchwarzGap,LocksAndSpread,StorageExists}.lean`; `RealStorage` rebuilt unchanged; `joined/axioms/AllAxioms.lean` (with `.names`, `.log`); `scripts/gen_all_axioms.py`.

Counts: 4 findings pushed, 3 new walls, 8 sentences fixed, 4 items recorded, the 3 assigned X items done. 12 Lean runs (11 compiles, 1 axiom run). Every final compile exits 0 with no warnings. No public name changed; four walls stronger by an added conjunct (`wall_fixed_not_multDomain`, `stable_faithful_wall`, `telescope_le_wall`, `wall_fixed_invertible_not_covariant`).

## READ-6-math

1. **Pushed and walled.** New three-state `tiltChannel` with Kraus operators `|0⟩⟨0|`, `|2⟩⟨2|`, `ψ⟨1|`; its dual fixes the Hermitian `H = diag(0, 16/25, 1)`, which does not commute with `ψ⟨1|`. `tilt_covariant_diagonal_iff` (a diagonal unitary `diag u` gives covariance exactly where `u 2 = u 0`); `tilt_exp_covariant_iff` (with `U t = exp ((t * I) • H)`, covariant under `U t` exactly where `e^{it} = 1`). Walls `wall_conserved_not_symmetry` (at `t = π` no covariance, `U π` unitary) and `SchwarzGap.exp_symmetry_state_wall` (the same with "no faithful invariant state"). Positive side: `covariant_exp_of_commute` (if `A` commutes with every Kraus operator, covariance under every `exp (c • A)`), `covariant_exp_of_fixed_of_faithful_state` (the same for a fixed `A` under a faithful invariant state). The reader's hand computation proved: `wallChannel_covariant_diagonal`, `wallChannel_covariant_exp_A3`; the old two walls' docstrings say they concern conjugation by a non-unitary matrix.
2. **Fixed and pushed.** The `StorageExists` head: the wall needs both the floor `0 ≤ φ` and infinitely many states or actions. `storage_exists_iff_of_finite [Fintype S] [Fintype A]`: a storage exists exactly where every returning course has nonnegative supply, by cycle removal through `SCourse` (a course visiting each state once). `Ramp.signed_bound` (the signed `φ n = -n` meets the bound across every step). New wall `Fan.no_storage` with `Fan.cycle_nonneg` (two states, infinitely many actions).
3. **Fixed and pushed.** The citation names Thm 2.5's three parts; the splitting and the spectral part are not proved. New `mem_stable_iff_iterate_gaps_of_unital` (for a unital channel the stable set is exactly where both gaps of every iterate of the dual vanish). Recorded: reading those gaps as the multiplicative domain of the iterate is Choi's characterization, proved here only for one step, since the iterates are not built as channels.
4. **Pushed.** `faithful_state_not_unital_not_scalar` on three states: `diag(2/9, 1/9, 2/3)` faithful and invariant; `Φ 1 ≠ 1`; `diag(1, 1, 0)` fixed and not a scalar. The two-state witness's fixed set being the scalars is a hand computation, not stated in Lean.

Not-counted wording: the "(b), first half" heading retitled, the docstring says no other theorem calls it; "the dual map keeps `ᴴ`" holds for every channel; `wall_fixed_invertible_not_covariant` also states that `1 + A3` does not commute with every Kraus operator; `eq_of_agree_reach_set` added to the head's walls; Arias–Gheondea–Gudder narrowed to what `review/LITERATURE.md` S5 records ("unital" only), noting that `wall_fixed_not_square` shows unitality of the operation alone is not enough (LITERATURE not edited).

## READ-6-X

- **Item 1.** `scripts/gen_all_axioms.py` generates one `#print axioms` line for every theorem of the eleven files: 416 theorems (380 before, 36 new). One run, exit 0: **414 on the standard three, 2 on none, 0 others**, no `sorryAx`. Three docstring-only edits after the run; the regenerated axiom file is byte-identical and the edited files recompiled with identical axiom lines.
- **Item 2.** Each wall states the premise it refutes as a conjunct: `wall_fixed_not_multDomain` (no faithful invariant state); `stable_faithful_wall` (`¬ DualFaithful shiftChannel`).
- **Item 6.** `telescope_le_wall` states the bound that holds beside each one that fails.

## Imports

`KrausConserved` now imports `Topology.Instances.Matrix`, `SpecialFunctions.Exponential`, `Trigonometric.Basic`; `exp_diagonal_eq` restates Mathlib's `Matrix.exp_diagonal` with the same proof, because that module is not built here.

## Recorded

The core form of the finite storage converse (listed states and actions, REGISTER G8); Choi's characterization beyond one step; the two-state fixed set; Rahaman's splitting and peripheral spectrum.
