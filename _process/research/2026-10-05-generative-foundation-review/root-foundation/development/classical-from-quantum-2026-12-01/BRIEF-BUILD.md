# Row CQ, stage A: build the Lean (classical from quantum, no hard cut)

## What we are doing

The repository maps 道理 / wisdom formally: minimal invariants proved in Lean 4 so humans and AI share one checkable common ground. Read `/Users/ren/theories/AGENTS.md` (seven rules) and `_process/board/rules.md` rules 9 and 10 first. Rule 1: the Lean first, constructive and sharp; statements say what we mean and join across layers. Rule 4: each thing said once; the general law below, the special law derived from it.

Ren asked (verbatim): "classical systems emerge from quantum, as we know it (like we are all composed by elements) - there should be no hard duality cut, right?" A scout (you, in an earlier run; your report is `tmp/cq/REPORT.md` in this worktree, your scratch `tmp/cq/Pinching.lean`) agreed and proposed four theorems. Ren: "land/claim all but use Astra to do the work, please." The row is `_process/board/rows/CQ.md` on main (read it with `git -C /Users/ren/theories show main:_process/board/rows/CQ.md`). The point of the row: classicality is a property of which preparations and readings one is coupled to inside ONE quantum model, and it comes in degrees — not a second kind of system.

## Where

- Worktree: `/Users/ren/theories/.claude/worktrees/cq-20261201`, branch `claude/cq-classical-from-quantum-20261201`, started at `0a82c0153e` (row SX round 4's tip, which carries `LayerJoins.QuantumCone`; it is in train TR-30M — do not touch that branch). `.lake/packages` and `.lake/build` are this worktree's own clones (writable); never touch `/Users/ren/theories/.../.lake` of the main checkout and never edit the main checkout at all (other sessions work there).
- Lean folder: `<wt>/experiments/integrated-correction/general-framework/generative-basis/lean/`, package `layer-joins/LayerJoins/`.

## Stage A (this run): the Lean only

1. **Complete and partial dephasing.** A new module in `LayerJoins` with a structural name in the existing vocabulary (e.g. `LayerJoins.Dephasing`; choose and justify). From your scratch: `pinch` (the Lüders channel of the basis projectors), `pinch_apply`, `pinch_state`, `pinch_range` (image = `Set.range diagState`), the pullback Riesz lemma, `pinched_effects_joint` (any two pulled-back effects jointly measurable, every finite dimension), `partial_same_diag_distance` ((1 − λ)·traceDist for equal diagonals). Tidy names; docstrings state exactly what is proved and its premises (no story beyond it).
2. **Commuting effects.** `Commute (rieszHerm e.form) (rieszHerm f.form) → JointEffectCompatible _ e f`, for unsharp effects, any finite dimension, no basis. Rule 9: place it BELOW `diagonal_effects_joint` (in `ClassicalFamilies` or a lower module) and make `diagonal_effects_joint` a corollary of it if that is the simpler proof; keep every existing theorem name and statement so downstream calls (QuantumCone, others) are unchanged. If the general proof is not simpler or the positivity instances fight, say so and keep both, stating why.
3. **Exact qubit threshold.** For `0 ≤ η ≤ 1`, unsharp `(I + ηX)/2` and `(I + ηZ)/2`: jointly measurable iff `2 * η^2 ≤ 1`. Necessity must test every table (via `jointEffectCompatible_iff_psd_table`), not only the displayed one. Rule 9: derive the landed `unsharp_joint_without_commuting` (η = ½) from it (keep its name and statement). Also say in a docstring, as proved fact only if proved, that basis dephasing alone keeps Z sharp and so reaches compatibility of the pulled-back X, Z only at λ = 1 (prove it if it is a short call of `SharpCompatibility`'s iff; otherwise leave it to the record's wording and tell me).
4. **Joins.** Look at `becoming/Becoming/Dephasing.lean` (recording followed by reduction gives integer two-branch dephasing), `IncompatibleObservables.lean` (Lüders channels; readout preserved iff commuting projectors), `SubalgebraBoundary.lean`, `QuantumL3` (`l3_commutative_recovers_l2`, `diagonal_iff_classical`), `DiagonalImage`. Make a call where a real one exists (a theorem that USES the other's content, not a conjunction or a decorative call; rule: no conjunction theorems). If `pinch` is already `ludersChannel basisProj …` from IncompatibleObservables, good — reuse, do not redefine. If the recording law cannot be joined without new scaffolding, say so rather than forcing it.

Do not install (no checkers, receipts, manifest, freeze counts, record, fronts): that is stage B, after an independent read.

## Compile and machine rules (shared Mac, load 20–80)

- `uptime` before each compile. One file at a time, pinned toolchain only: `lake +leanprover/lean4:v4.30.0-rc2 …` (plain `lake` uses elan's other toolchain and deletes oleans). In this worktree you may `lake +leanprover/lean4:v4.30.0-rc2 build LayerJoins.<Module>` for the modules you touch and those importing them inside `LayerJoins` (QuantumCone etc.) to prove nothing downstream broke. No full builds of other packages, no test suites, no gates.
- `#print axioms` for every headline theorem: expect only `propext`, `Classical.choice`, `Quot.sound`.
- Never `git prune`, `gc --prune`, `git clean`, push. No subagents.

## Commit

When it compiles, commit the Lean only on `claude/cq-classical-from-quantum-20261201` with a message starting `Row CQ: ` that says what is proved, ending ` (AI-written)`. NO `Co-Authored-By` trailer.

## Report (final answer)

Commit hash; per theorem: exact Lean statement, where it lives, what it calls; rule-9 changes to landed theorems (old proof → new call) and what you kept and why; build results per module and axioms; anything that did not go as planned or that you doubt.
