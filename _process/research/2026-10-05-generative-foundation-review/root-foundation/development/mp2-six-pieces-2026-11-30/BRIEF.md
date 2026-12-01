# Brief for the lanes of row MP2 (30 November 2026)

## What we are doing

The project (`~/theories`, see `AGENTS.md`) maps 道理 / wisdom: the invariants of how open adaptive systems persist, go blind, lock and compose across scales. It proves them in Lean 4 so that humans and AI share one checkable ground. Row MP added pieces from logic, topology, other mathematics and philosophy of science: 27 modules, now in train TR-30C. Its report listed six pieces as not proved. Ren said: "let's dig into them", and then "Please, let's get those things down. And for what stays unproved, it will be the next step."

Row MP2 proves each of the six **in the form that is in reach**, and says plainly what stays unproved. The dig that chose the forms is `/Users/ren/theories/tmp/math-logic-gaps-2026-11-30/SIX-NOT-PROVED.md`; read your lane's section there.

The aim is not more Lean. It is Lean whose statements say what we mean and join laws already there. A theorem that calls an existing law, or makes one its case, is worth more than an island. Constructive principles and sharp obstructions count most. A wall is a witness that a premise is needed.

## Where things are

- `W` = `/Users/ren/theories/.claude/worktrees/mp2-six-pieces-20261130`, a worktree on the train TR-30C tip `c8723babb4`. It holds row MP's modules. **Read the stock there, not in the main checkout.**
- `WL` = `W/experiments/integrated-correction/general-framework/generative-basis/lean`. Core modules are in `WL/becoming/Becoming/`.
- `ML` = `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`, the main checkout's Lean folder. Only it has the built Mathlib (`.lake`).
- `R` = `/Users/ren/theories/tmp/mp-round2-2026-11-30`. Your lane folder is `R/lanes/<lane>/`.
- Statements of the core theorems as of 29 November: `/Users/ren/theories/tmp/theorem-stock-survey-2026-11-29/map/stmts.jsonl`. Row MP's 27 modules are newer than that file; grep `WL/becoming/Becoming/` for them.

## Rules for every lane

- **Sweep first.** Before writing a theorem, grep the stock for it in its several casts: by name, by the shape of the statement, in the records (`W/theories/becoming/results/records/`). If it is already proved, cite it and do not reprove it. Use bash for greps: in zsh an unquoted variable holding several paths is one argument.
- **Write only inside `R/lanes/<lane>/`.** Edit no file of the repository or of any worktree. Run no git command that changes anything. Do not touch `.claude/worktrees/math-logic-gaps-20261130`.
  - Core modules go at `R/lanes/<lane>/overlay/Becoming/<Name>.lean`.
  - Mathlib-side files go at `R/lanes/<lane>/<Name>.lean`.
- **Lean runs go only through `R/mpq.sh`**, one at a time, about 25 runs per lane at most. The script waits for the row's claim, for free memory and for a queue slot. If it exits 75, nothing ran: keep writing and try again later. Never run `lake build`, a core run, the gate or a test suite.
  - Core: `cd WL/becoming && R/mpq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py R/lanes/<lane>/overlay Becoming.<Name>`. It must end with `unclean: []` and `with_axioms: {}` for your module. Run it through a bash script if you name several modules.
  - Mathlib side: `cd ML && R/mpq.sh lake +leanprover/lean4:v4.30.0-rc2 env lean <file>`. Always name the toolchain; a bare `lake` removes shared compiled files. If your file imports a module that is not built in `ML/.lake` (for example `Representation.Perron`, which is unlanded), compile that module to a private olean under your lane folder with `lean -o`, and put that folder first in `LEAN_PATH` (get the rest from `lake +leanprover/lean4:v4.30.0-rc2 env printenv LEAN_PATH`). Write nothing into `ML/.lake`.
- **Core modules use only `Init` and the core's own modules**: no Mathlib, and no `propext`, `Classical.choice` or `Quot.sound` in any declaration. `simp`, `omega`, `decide` and `funext` often bring one in; the build prints it. Use term proofs, `rw`, `cases`, `induction`, `calc`, and the lemmas in `WL/becoming/Becoming/Prelude.lean` and `CoreHelpers.lean`. Where a statement needs a classical principle, prove what holds without it and name the remainder.
- **Mathlib-side files** may use the three standard axioms and must not use the keyword `private`.
- No `sorry`, no `axiom`, no warnings. Never weaken a statement silently.
  - If a frozen target is false, do not just narrow it. Find the form that holds and push it to its end: the exact condition, an iff, or the witness that stops it. Report the original with its counterexample (Ren, 29 November).
  - If a target resists after honest effort, stop and report it as not proved, with the obstacle.
- **Names and docstrings** say what is proved, with its premises, in plain English. Do not call a theorem "Conley's theorem", "Brouwer's theorem", "the Perron–Frobenius theorem" or "Kolmogorov complexity" unless the statement is that. A reading (what the theorem means for a regulator, a lineage, an observer) is marked as a reading. Whether an actual system meets the premises is never claimed.
- "By proof term" means the new proof calls the named existing theorem, not that two statements look alike.
- No Co-Authored-By lines anywhere.
- **Report.** Write `R/lanes/<lane>/REPORT.md` and return its text as your answer. It has, in this order:
  1. What the lane proves, in two to five sentences with premises.
  2. Every theorem: name, a one-line faithful statement, and the stock theorems its proof calls.
  3. The last build: `unclean`, `with_axioms`, theorem count; for Mathlib files, clean or not.
  4. Each frozen target: proved, narrowed (how), pushed further (how), or not proved (why).
  5. What you found already in the stock.
  6. What stays unproved, and doubts.
  No file dumps. Save the last build output beside it.

## The lanes

### imp: the internal model principle (core, `Becoming.InternalModel`)

Imports `Becoming.RequisiteVariety` (read it and `Blanket.lean` first: `Blanketed`, `Parts`, `course`, `HeldAt`, `Detects`, `model_of_held`, `model_steps`, `unreturning_needs_unlisted_agent`, `detects_needed`).

The fact that makes it close: `nextInternal : I → S → A → I` and `nextActive : I → S → A → A` never read the external part. So with the sensed value held at `o`, the pair (internal, active) runs by itself.

Targets:
1. `frozen b o : I × A → I × A`, the regulator's own step with the sensory part fixed at `o`.
2. **The held regulator runs frozen.** Under `HeldAt b o x`, the (internal, active) parts of `b.course x (1 + k)` are the `k`-th iterate of `frozen b o` on those of `b.course x 1`. Get the indices right; say from which step it holds.
3. **Held regulators are blind.** Two courses held at `o` whose regulators agree at step 1 have regulators that agree at every later step, with no premise on their worlds and without `Detects`.
4. **The world is read off the frozen regulator** (the internal model). Under `Detects` and `HeldAt`: if two iterates of the frozen regulator are equal, the world's parts at the two steps are equal. Its proof calls `model_of_held`.
5. **Return.** If the frozen regulator returns after `k` steps, the world's course from step 1 has period `k`. Derive the statement of `unreturning_needs_unlisted_agent` from this and a stock pigeonhole, as a named corollary, if it goes through; say so if not.
6. **An exosystem.** Where the world steps by itself (`nextExternal s a e = α e` for all `s`, `a`): the relation "regulator state `r` is on the frozen orbit at a step where the world is `e`" is single-valued and is carried along: from `(r, e)` to `(frozen r, α e)`. Look for a stock notion this is a case of (a law read through a map: `Readout`, `Learning.Lumped`, `Description`, a simulation in `Kernel/`), and state it through that notion if one fits.
7. **Agreement until the error shows.** Two courses whose regulators agree at step 1, and whose sensed values are both `o` at steps `1 … n`, have regulators that agree up to step `n + 1`. So a change in the world reaches the regulator only through a sensed value that leaves `o`. State exactly which step.
8. **Wall: holding what it senses does work.** A blanket where the sensory part passes the world through, `Detects` holds, the world never returns, a regulator with finitely many (internal, active) values holds some other outcome fixed, and `HeldAt` fails. So without holding the sensed value no model is needed.

Tests: the `Ramp` witness of `RequisiteVariety` meets targets 2 and 4 at computed values (by `rfl` or `decide`); the wall meets every premise except the one it drops.

### perron: dominance and settling (Mathlib side, `R/lanes/perron/PerronGap.lean`)

Imports `Representation.Perron` (in `WL/representation/Representation/Perron.lean`, unlanded: compile it to a private olean). Read it first: `step`, `rate`, `exists_pos_eigen_of_pos`, `exists_pos_eigen_of_primitive`, `pos_eigen_unique`, `eigen_abs_le_rate`, and the transpose laws.

Targets, for a finite index type with `n` members:
1. **Spread contraction.** For `P` with nonnegative entries, rows summing to one and every entry at least `δ`: if `m ≤ f j ≤ M'` for all `j`, then `(P f) i − (P f) k ≤ (1 − n δ) (M' − m)` for all `i`, `k`. Then the `t`-step form with `(1 − n δ)^t`.
2. **Division by the eigenvector.** For `M` nonnegative with a positive eigenvector `v` at `ρ > 0`, the matrix `M i j * v j / (ρ * v i)` is stochastic, and `(M^t x) i / ρ^t = v i * (P^t (x / v)) i`.
3. **Settling.** For `M` with all entries positive: for every `x`, the ratios `(M^t x) i / (ρ^t * v i)` have a common limit `c`, approached at the rate `(1 − n δ)^t` with an explicit bound. If the positive left eigenvector is at hand, `c = (w ⬝ᵥ x) / (w ⬝ᵥ v)`.
4. **Strict dominance with a gap.** For positive `M`, every complex eigenvalue `λ` with a nonzero eigenvector `u` has `u` a multiple of `v` and `λ = ρ`, or `‖λ‖ ≤ (1 − n δ) ρ`.
5. **Simplicity.** Every eigenvector at `ρ` is a multiple of `v`; and `(M − ρ) u = v` has no solution (through the positive left eigenvector).
6. **Primitive matrices.** If `M^k` is positive, every eigenvalue other than `ρ` is strictly smaller in size.
7. **Walls.** The 2×2 identity: two independent eigenvectors at the rate, nothing forgotten. The 2×2 swap: eigenvalue `−1`, of the same size as the rate. So positivity of a power is needed.
8. If cheap: for a 2×2 matrix of natural numbers, relate the contraction to the core's `ShareMixing.pool_gap` by a stated theorem. If not, say it is a recognition.

Here `δ` is the least entry of the stochastic matrix of target 2; state the gap in terms a reader can compute.

### tree: a critical probability on the binary tree (core, `Becoming.TreeThreshold`)

Read `WebEnsembles.lean`, `Correlation.lean`, `Typicality.lean`, `ConditionalWeights.lean` and row WD's `RuinAndTime.lean` first.

Setting: the binary tree of depth `n`, each link kept with weight `p` or dropped with weight `q`, independently. Define the configurations concretely (for example `Conf 0 = Unit`, `Conf (n + 1) = (Bool × Conf n) × (Bool × Conf n)`), their weight, and the event "the root is joined to depth `n` by kept links". Let `S n` be the total weight of that event and `T n` the total weight of all configurations.

Targets:
1. **The recursion is a theorem about the ensemble**, not a definition: `T (n+1) = ((p+q) * T n)^2`, and `S (n+1) = p * S n * (2 * (p+q) * T n − p * S n)`, stated without subtraction.
2. **Below.** `S n * (p+q)^n ≤ (2*p)^n * T n` for all `p`, `q`, `n`: where `2p < p+q` the share falls geometrically.
3. **Above.** If `q < p` then `(p−q) * (p+q) * T n ≤ p^2 * S n` for every `n`, stated without subtraction: the share never falls below a positive floor.
4. **At the threshold** (`p = q`): `T n ≤ (n+1) * S n` and `(n+4) * S n ≤ 4 * T n` for every `n`: the share falls like `1/n`.
5. **The three regimes are exclusive:** the floor of target 3 fails for `p ≤ q` (for every positive floor `a : b` there is a depth where the share is below it), with the depth given.
6. **Joins.** Attempt each and say which holds by proof term:
   - the tree as a kept-links web of `WebEnsembles`, the event as its connection event;
   - the two subtrees' failures multiply, as the equality case of `Correlation`'s Harris law;
   - target 2 as a first-moment count through a stock counting law.
7. **Reading, marked as one:** a lineage in which each member has two possible continuers, each kept with share `p/(p+q)`, persists with positive share exactly when the mean number of continuers exceeds one. Row WD's `RuinAndTime` is the neighbour; cite it.

Tests: `S` and `T` at depths 0 to 3 for `(p, q) = (1, 1)`, `(2, 1)`, `(1, 2)`, by `decide` or `rfl`, written down before the build.

### conley: the split at a resolution, with separation (core, `Becoming.ConleyResolution`)

Imports `Becoming.ConleySplit` and `Becoming.Kernel.Enriched`. Read `ConleySplit.lean` first (`reach_split`, `law_split`, `returning_split`, `Reach`, `reachCount`) and `Kernel/Enriched.lean` (`QuasiDist`, `OrderedScale`).

Targets:
1. **Separation.** On listed configurations (the premises of `reach_split`), a reading into `Nat` that never rises along a step, falls strictly exactly on steps that cannot be undone, and takes equal values at two configurations **exactly when each reaches the other**. One way: the sum over reached listed configurations of two to the power of their index. Its first two clauses should call `reach_split` or share its lemmas.
2. **Chains.** For a law `T : S → S`, a `QuasiDist` and a resolution `ε`, the process "from `x` step to any `y` with `d (T x) y ≤ ε`" (with that comparison decided). Target 1 applies at every `ε`: state it.
3. **Finer sees less.** If `ε ≤ ε'`, reach at `ε` gives reach at `ε'`. Every real step is a step at every `ε`. Name the premises on the scale that are used.
4. **Exact below the least distance.** If `d x y ≤ ε` only when `x = y`, reach at `ε` is reach under `T`, and the reading of target 1 has `ConleySplit`'s clauses for `T`, by proof term.
5. **Witness.** Three points on which a configuration returns at a coarse `ε` and does not return at a fine one.
6. **Reading, marked as one:** an observer at resolution `ε` cannot tell returning within `ε` from returning.

Not proved, and to be said in the module docstring: the limit as `ε` goes to zero on a compact space (Conley's theorem), and attractor–repeller pairs. The finite route is Kalies, Mischaikow and VanderVorst (2005); cite it as unverified against the text.

### brouwer: a nearly fixed cell in two dimensions (core, `Becoming.GridFixedPoint`)

Imports `Becoming.CircleAggregation`. Read it first: `Near`, `turns`, `NearGrid` (a near labelling of the grid square `{0..N}²` by places of an `n`-cycle), `Flat`, `flat_iff_potential`, `closed_turns_whole`, `short_closed_turns_zero`, `stair_same_row_then_column`, `same_of_loop`.

Targets:
1. **The degree law of a grid square.** For a `NearGrid N n` whose cells are all flat, the walk around the boundary of the square turns zero times. So if the boundary walk turns a nonzero number of times, some cell is not flat, and it is found by search. By proof term from the circle lane's laws.
2. **Four labels at one cell.** For labels on the 4-cycle (the quadrants), a cell that is not flat has all four labels at its corners. State what "not flat" gives at `n = 4`, using `closed_turns_whole`.
3. **A sign-change cell** (Poincaré–Miranda on the grid). Two integer-valued readings `u`, `v` on the grid square (integers as the lane's difference pairs, or as two natural-number readings compared), with `u` not positive on the left side and not negative on the right, `v` likewise on the bottom and top, and a nearness premise you state exactly. Then some cell has corners at which the quadrant labels go round. State the premise that makes the labelling near, and a wall showing it is needed.
4. **A nearly fixed cell.** For `F` from the grid square to itself that moves neighbours to neighbours (each coordinate changes by at most one), some point `x` has `F x` within `K` of `x` in each coordinate, with `K` explicit and as small as you can prove. Walls: a map with no exactly fixed point, so `K = 0` fails; and what you can show about `K`.
5. **One dimension as a case.** The one-dimensional statement through the stock's `Hexagram.rises_between` or `Equilibria.sperner_one`, cited or called.

Not proved, and to be said: dimensions above two, exact fixed points over the reals (not provable without a classical principle; the intermediate value theorem is LLPO, cited and not proved here), Kakutani, Nash beyond 2×2.

### complexity: descriptions on a universal machine, and Chaitin's limit (core `Becoming.DescriptionComplexity`; then a Mathlib-side instance if it goes through)

Imports `Becoming.ShortDescriptions`. Read it first (`few_short_descriptions`, the LLPO calibration, `gap_needs_bits`).

Design, decided before the build. The function "least description length" is not computable, so the core states the relation. A machine is not built from scratch in the core. The law is stated for any numbered family of fuelled partial functions with a universal member, and Mathlib's partial recursive codes are to be shown an instance on the Mathlib side.

Core targets:
1. A family `run : Nat → Nat → Nat → Option Nat` (index, input, fuel), monotone in fuel. `Computes e w x` means some fuel gives `some x`. The size of a description `w` is its bit length (define it; `Nat.size` is Mathlib's).
2. `Universal U`: for every index `e` and input `w`, `U` on the word `(2 * w + 1) * 2 ^ e` computes exactly what `e` computes on `w`. That word's size is `size w + 1 + e`; prove that.
3. `Described e k x`: some `w` of size at most `k` has `Computes e w x`.
4. **Invariance.** `Universal U → Described e k x → Described U (k + e + 1) x`.
5. **Incompressibility.** For every index and every `k`, fewer than `2^(k+1)` values are described within `k`. By proof term through `ShortDescriptions` or the stock counting law it calls; say which.
6. **Chaitin's limit.** Let `s` be an index that is sound as a certifier: whenever `s` on input `n` computes `x`, `x` is not `Described U n`. Then `s` computes nothing on any `n` with `size n + s + 1 ≤ n`; give an explicit bound `c` in terms of `s` beyond which this holds. The proof is Berry's: the word `(2n+1) * 2^s` describes `x` within `size n + s + 1`.
7. **No member of the family certifies without bound.** A corollary of target 6, stated as a relation.
8. **Not vacuous.** A concrete small family with a universal member, by a fuelled definition, with one computed description.
9. Walls: without soundness the limit fails (a witness); with a pairing whose size is not additive, invariance fails (a witness or an argument marked as one).

Mathlib side (`R/lanes/complexity/KolmogorovCodes.lean`), only after the core is clean. `Mathlib.Computability` is **not built** in `ML/.lake`. Do not build it there. If you attempt the instance, compile the needed Mathlib source files one at a time to private oleans under your lane folder with `lean -o`, checking memory through `mpq.sh` each time, at most about 12 compiles. Targets: the family `fun e w fuel => (Nat.Partrec.Code.evaln fuel (decode e) w)` (or the nearest form) has a universal member; and, classically, the function `K` as a least size with the invariance theorem. If the private compile does not go through, stop and report exactly what failed: the instance then stays owed, which is acceptable.

Not proved, and to be said: that the core's family is all computable functions (that is the Mathlib instance), and prefix-free complexity.
