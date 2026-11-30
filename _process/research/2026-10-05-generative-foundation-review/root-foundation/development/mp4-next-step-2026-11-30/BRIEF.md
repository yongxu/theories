# Brief for the lanes of row MP4 (30 November 2026)

*AI-written.*

## What we are doing

The project (`/Users/ren/theories`, see `AGENTS.md`) maps 道理 / wisdom: the invariants of how open adaptive systems persist, go blind, lock and compose across scales. It proves them in Lean 4, so that humans and AI share one checkable ground. Row MP2 proved six pieces of mathematics in the forms then in reach (an internal-model law, a gap below the Perron root, a critical weight on the binary tree, Conley's split at a resolution, a nearly fixed point on the grid, description complexity with the limit of a sound certifier) and listed what stayed unproved. Ren said: "let's go on to the next step, what stays unproved".

Row MP4 takes each open piece **in the form now in reach** and says plainly what is still out. The dig that chose the forms is `tmp/mp-round3-2026-11-30/NEXT-STEP.md`; read your lane's section there.

The aim is not more Lean. It is Lean whose statements say what we mean and join laws already there. A theorem that calls an existing law, or makes one its case, is worth more than an island. Constructive principles and sharp obstructions count most. A wall is a witness that a premise is needed.

## Where things are

- `W` = `.claude/worktrees/mp2-six-pieces-20261130`, a git worktree on branch `claude/mp4-next-step-20261130`. It holds row MP2's modules. **Read the stock there, not in the main checkout** (the main checkout does not have row MP2's modules yet).
- `WL` = `W/experiments/integrated-correction/general-framework/generative-basis/lean`. Core modules are in `WL/becoming/Becoming/`.
- `ML` = `experiments/integrated-correction/general-framework/generative-basis/lean`, the main checkout's Lean folder. Only it has the built Mathlib (`.lake`).
- `R` = `tmp/mp-round3-2026-11-30`. Your lane folder is `R/lanes/<lane>/`.
- `Q` = `tmp/mp-round2-2026-11-30`, the last round's folder: its guarded Lean runner `Q/mpq.sh` and `Q/build_core.sh`, and its lanes for examples of finished modules and reports.

## Rules for every lane

- **Sweep first.** Before writing a theorem, grep the stock for it in its several casts: by name, by the shape of the statement, in the records (`W/theories/becoming/results/records/`). If it is already proved, cite it and do not reprove it.
- **Write only inside `R/lanes/<lane>/`.** Edit no file of the repository or of any worktree. Run no git command that changes anything. Do not commit.
  - Core modules go at `R/lanes/<lane>/overlay/Becoming/<Name>.lean`.
  - Mathlib-side files go at `R/lanes/<lane>/<Name>.lean`.
- **Lean runs go only through the guarded runner**, one at a time, about 25 runs per lane at most. It waits for free memory and for a slot in a queue the whole machine shares; a wait of minutes is normal, because this Mac is heavily loaded and ran out of memory this morning. If it exits 75, nothing ran: keep writing and try again later. Never run a bare `lake`, `lake build`, a core run, the gate or a test suite.
  - Core: `Q/build_core.sh R/lanes/<lane>/overlay Becoming.<Name> > R/lanes/<lane>/build.json 2> R/lanes/<lane>/build.err`. It prints one JSON object and must end with `"unclean": []` and `"with_axioms": {}` for your module.
  - Mathlib side: `cd ML && Q/mpq.sh lake +leanprover/lean4:v4.30.0-rc2 env lean <file>`. Always name the toolchain. If your file imports a module that is not built in `ML/.lake`, compile that module to a private olean under your lane folder with `lean -o` and put that folder first in `LEAN_PATH` (see `Q/lanes/perron/run.sh` and `Q/payload/mathlib.sh` for how). Write nothing into `ML/.lake`.
- **Core modules use only `Init` and the core's own modules**: no Mathlib, and no `propext`, `Classical.choice` or `Quot.sound` in any declaration. `simp`, `omega`, `decide` and `funext` often bring one in; the build prints it. Use term proofs, `rw`, `cases`, `induction`, `calc`, and the lemmas in `WL/becoming/Becoming/Prelude.lean` and `CoreHelpers.lean`. Where a statement needs a classical principle, prove what holds without it and name the remainder.
- **A core module must not import an instance or application module.** The lists `INSTANCES` and `APPLICATIONS` in `WL/becoming/check_becoming.py` name them (`Becoming.Hexagrams` and others). The scratch build does not check this; you must.
- **Mathlib-side files** may use the three standard axioms and must not use the keyword `private`.
- No `sorry`, no `axiom`, no warnings. Never weaken a statement silently.
  - If a frozen target is false, do not just narrow it. Find the form that holds and push it to its end: the exact condition, an iff, or the witness that stops it. Report the original with its counterexample.
  - If a target resists after honest effort, stop and report it as not proved, with the obstacle.
- **Names and docstrings** say what is proved, with its premises, in plain English. Do not name a theorem after a classical result unless the statement is that result. A reading (what the theorem means for a regulator, a lineage, an observer) is marked as a reading. Whether an actual system meets the premises is never claimed. A docstring sentence that names a theorem must not drop one of its premises.
- "By proof term" means the new proof calls the named existing theorem, not that two statements look alike.
- **Report.** Write `R/lanes/<lane>/REPORT.md` and return its text as your answer. In this order:
  1. What the lane proves, in two to five sentences with premises.
  2. Every theorem: name, a one-line faithful statement, and the stock theorems its proof calls.
  3. The last build: `unclean`, `with_axioms`, theorem count; for Mathlib files, clean or not, and the axioms.
  4. Each frozen target: proved, narrowed (how), pushed further (how), or not proved (why).
  5. What you found already in the stock.
  6. What stays unproved, and doubts.
  No file dumps.

## The lanes

### imp2: the internal model, the other half and its calibration (core, `Becoming.InternalModelSufficiency`)

Imports `Becoming.InternalModel` (read it first, and `RequisiteVariety.lean` and `Blanket.lean` under it: `Blanketed`, `Parts`, `course`, `agentParts`, `frozen`, `held_runs_frozen`, `HeldAt`, `Detects`, `world_of_frozen`, `world_returns`, `FrozenReading`, `listedModel`, `listed_model_decodes`, `listed_model_factors`). The stock's limited principle is `Becoming.LPO` in `Change.lean`; `Likeness.lean` has `LLPO`.

Row MP2 proved necessity: a regulator whose sensed value stays fixed runs by one map of its own (`frozen b o`), and where the blanket detects the world, the world's course is read off that run. This lane proves the other half, joins the two, and calibrates the one place where row MP2 needed a list.

Targets:
1. **Sufficiency: a regulator that carries a model holds.** Let `m : I × A → E` send the regulator's parts to a world part. Suppose that along the orbit of `frozen b o` from the start's parts (or for all parts, as a corollary) the model commutes with the steps, `b.nextExternal o r.2 (m r) = m (frozen b o r)`, and acting by it keeps the sensed value, `b.nextSensory o r.2 (m r) = o`. Then a start whose sensed value is `o` and whose world part is `m` of its parts has sensed value `o` at every step, so `HeldAt b o x`, and its world part at step `n` is `m` of the `n`-th frozen iterate. State the premises on the reached states only, and the all-states form as its case. Say exactly from which step each conclusion holds.
2. **Each premise of target 1 is needed.** A witness where the model commutes with the steps but the sensed value leaves `o`, and one where the sensed value is kept for one step by a map that does not commute.
3. **The equivalence, for a world that steps by itself.** With `Detects b`, the world stepping by itself (`∀ s a e, b.nextExternal s a e = α e`), the regulator's parts listed on the window and their equality decided (the premises of `listed_model_factors`): the course holds `o` from step 1 exactly when some `m` satisfies target 1's premises along the frozen orbit from step 1 and gives the world's part there. One direction is `listedModel` with `listed_model_decodes` and `listed_model_factors`; the other is target 1. If the listing premise cannot stand outside the equivalence (it speaks of the held course), state the two directions as two theorems and say why.
4. **The regulator's orbit covers every world it holds against.** Two blanketed laws with the same `nextInternal` and `nextActive` have the same frozen map. So if one regulator start is held at `o` under both, each detecting its world, then wherever the frozen orbit returns, both worlds return. Two calls of `world_returns`.
5. **A model as a function, without a list, gives the limited principle.** Define the principle: for every type `T` with decided equality, map `F : T → T`, start `r`, and course `w : Nat → E` that is single-valued on the orbit (`Law.orbit F r j = Law.orbit F r k → w j = w k`), some `f : T → E` has `f (Law.orbit F r k) = w k` for every `k`. Prove that it gives `Becoming.LPO`. A witness that works on paper: for a Boolean sequence `s` with at most one `true` (the first `true` of any sequence), states `Option Nat` with `F (some n) = if s n then none else some (n + 1)` and `F none = none`; the world's part is `inl j` before the orbit reaches `none`, and after it a value that carries a proof that some place is `true` (a subtype). Then `f none` either carries that proof or shows no place is `true`. Check the argument; if only `LLPO` comes out, prove that and say what stopped `LPO`.
6. **Target 5 at a held, detecting regulator**, if it goes through: a blanketed law with `Detects` and `HeldAt` whose `FrozenReading` is the reading of target 5, so that the calibration is literally about row MP2's model. `Detects` quantifies over every pair of configurations, so the world's type must not contain parts that never occur. If it does not go through, report the precise obstacle.
7. **The other way, as far as it goes.** Where being on the orbit is decided as data (for example `∀ t, Decidable (∃ k, Law.orbit F r k = t)`), the function of target 5 exists, by a search for the step. Use an axiom-free unbounded search if the stock has one (grep `Onward`, `CausalGrowth`, `Prelude`); if the search needs an axiom, stop and report. Say in a docstring why `LPO` as a proposition does not give it in Lean's core (a decision as a proposition is not a decision as data).

Tests: target 1 at `RequisiteVariety.Ramp` or `InternalModel.Follower` at computed values, by `rfl` or `decide`; each wall meets every premise except the one it drops.

### lin: the linear internal model (Mathlib side, `R/lanes/lin/LinearInternalModel.lean`)

Self-contained over Mathlib (linear maps over a field, `Polynomial.aeval`, `minpoly`, `Module.End` eigenvalues; check that each Mathlib module you import has an `.olean` under `ML/.lake/packages/mathlib/.lake/build/lib/lean/` before relying on it). It is the linear form of row MP2's `InternalModel.world_of_frozen`; read that module's header for the reading.

Setting: a field `𝕜`; a controller `F : V →ₗ[𝕜] V` with output `K : V →ₗ[𝕜] U`; an exosystem `S : W →ₗ[𝕜] W` whose needed input is `Γ : W →ₗ[𝕜] U`.

Targets:
1. `Generates F K z S Γ w : Prop := ∀ t, K ((F ^ t) z) = Γ ((S ^ t) w)`: from the state `z`, the controller's own dynamics put out the input the exosystem needs from `w`.
2. **Annihilators transfer.** Under `Generates`, every polynomial `p` with `aeval F p z = 0` has `Γ (aeval S p ((S ^ t) w)) = 0` at every `t`.
3. **Under observability, they annihilate the exosystem's state.** If the only `u` in the span of the `S ^ t w` with `Γ (S ^ t u) = 0` for all `t` is zero, then `aeval S p w = 0`. So in finite dimension `aeval S (minpoly 𝕜 F) w = 0`.
4. **Every excited, observed mode is a mode of the controller.** If `S w = μ • w` and `Γ w ≠ 0`, then `μ` is a root of every polynomial that annihilates `z` under `F`; in finite dimension `μ` is an eigenvalue of `F` (`Module.End.hasEigenvalue_of_isRoot` on the minimal polynomial, if it is built).
5. **Where `Generates` comes from.** A closed loop: plant `x ↦ A x + B u + E w`, error `e = C x + D w`, controller `z ↦ F z + G e`, input `u = K z`. If the error is zero at every step, the controller's state at step `t` is `F ^ t z₀` (the linear form of `InternalModel.held_runs_frozen`). State what further premise turns this into `Generates` (for example `B` injective and the course on `x = Π w` with `Π S = A Π + B Γ + E`), and prove it under that premise.
6. **Walls.** Without observation nothing is forced (`Γ = 0`: every controller generates). Without excitation nothing is forced (`w = 0`).
7. **Witness.** For the rotation `S = !![0, -1; 1, 0]` over `ℝ` and `Γ` the first coordinate, no one-dimensional controller generates the signal from a nonzero `w`; a two-dimensional one does.

Not claimed: Francis and Wonham's theorem. Its hypothesis is regulation that survives perturbation of the plant; this lane has exact regulation on one course.

### perron2: a primitive web through its positive power (Mathlib side, `R/lanes/perron2/PerronPrimitive.lean`)

Imports `Representation.PerronGap` (row MP2's, at `WL/representation/Representation/PerronGap.lean`; compile it and `Representation.Perron` to private oleans as `Q/payload/mathlib.sh` does). Read both first.

Row MP2 proved settling and the one line of generalized eigenvectors for matrices with positive entries, and for a nonnegative matrix with a positive power only strict dominance. This lane carries the other two across.

Targets, for nonnegative `M` on `n` kinds with `M ^ k` positive, `k > 0`, positive eigenvector `v` at `ρ > 0`:
1. A positive left eigenvector at the same `ρ` (through the transpose, as `PerronGap.exists_left_eigen` does for positive matrices).
2. **The spread never grows** under a matrix with nonnegative entries and rows summing to one (`spread_step` at `δ = 0`, as its case).
3. **Settling of the whole sequence.** With `δ` the least entry of the divided matrix of `M ^ k` at `ρ ^ k`, and `m ≤ x / v ≤ M'`: every ratio `(M ^ t x) i / (ρ ^ t * v i)` is within `(1 - n δ) ^ (t / k) * (M' - m)` of `(w ⬝ᵥ x) / (w ⬝ᵥ v)`, and the ratios converge to it. The proof applies `PerronGap.settling` and `limit_is_left_ratio` to `M ^ k` and target 2 to the remainder `t % k`.
4. **One line.** Every complex `u` with `(M - ρ) ^ m u = 0` for some `m` is a multiple of `v` (from `positive_simple` on `M ^ k`, since `M ^ k - ρ ^ k` is `M - ρ` times a polynomial in `M`).
5. The wall is the stock's `swap_wall`; cite it and say which premise it drops.

Not claimed: simplicity as a root of the characteristic polynomial (the Mathlib lemma joining it to the generalized eigenspace is in a module that is not built); the irreducible but imprimitive case.

### tree2: the exact rate below the threshold (core, `Becoming.TreeSubcritical`)

Imports `Becoming.TreeThreshold` (read it first: `whole`, `reached`, `cut`, `whole_succ`, `reached_succ`, `share_le_first_moment`, and how `share_le_four_over` and `threshold_floor` are proved through the reciprocal of the share).

Targets, in natural numbers with no subtraction (`c + p = q` for `p < q`):
1. **A lower bound at the first-moment rate.** `(2 * q + p) * c * (2 * p) ^ n * whole p q n ≤ 2 * q ^ 2 * reached p q n * (p + q) ^ n` for every `n`. In shares: with `m = 2p / (p + q)`, `share n ≥ ((2q + p)(q − p) / (2 q²)) · m ^ n`.
2. **The rate is exact.** With `share_le_first_moment` (`share n ≤ m ^ n`), the share lies between two positive constants times `m ^ n`; state both sides in one theorem.
3. Tests at depths 0 to 2 for `(p, q)` equal to `(1, 2)` and `(1, 3)` by `decide`, written before the build.

How the bound was found (check it; it was verified exactly for `n ≤ 10` on six weight pairs): with `s` the share and `a n = m ^ n / s n`, the recursion `s (n+1) = m · s n − (m² / 4) · (s n)²` gives `a (n+1) = a n + (m ^ (n+1) / 4) / (1 − m · s n / 4) ≤ a n + m ^ (n+1) / (4 − m)`, since `s n ≤ 1`. Summing, `a n ≤ 1 + m / ((4 − m)(1 − m)) = 2 q² / ((2q + p)(q − p))`. In natural numbers this needs an invariant with a partial geometric sum; find the cross-multiplied form that goes through by induction. If the constant must be weakened to close the induction, give the best that goes through and say what stopped the stated one.

Reading, marked as one: below the threshold a lineage's share of surviving falls at exactly its mean number of continuers per level.

### conley2: Conley's theorem on listed spaces, and the open calibration (core, `Becoming.ConleyListed`)

Imports `Becoming.ConleyResolution` (read it first, with `ConleySplit.lean` and the scale of `Kernel/Enriched.lean`: what order it has, whether it has a strict order, what is decided).

Row MP2's chains step to anything within `≤ ε` and it says that the usual definition uses `< ε` and that the passage `ε → 0` is not taken. On `Nat` with `≤` the resolution `1` is already coarse (its line witness). This lane takes the passage on listed spaces.

Targets:
1. **Strict chains.** The process stepping from `x` to any `y` with `d (T x) y < ε`, for a scale with a strict order (define it from the scale's order if it has none). Its relation to row MP2's `chainProcess`: a strict step at `ε` is a `≤` step at `ε`; state what else holds.
2. **A least positive distance.** On listed configurations, with the scale's order total and decided, `0 ≤ d x y`, and `d x y = 0` only for `x = y`: there is `ε₀` with `0 < ε₀` such that `d x y < ε₀` only for `x = y` (the least positive distance in the list of pairs, or any positive element if there is none; name the premise that supplies one).
3. **The chain-recurrent set is the returning set.** With also `d x x = 0`: a configuration returns by strict chains at every `ε > 0` exactly when it returns under `T`.
4. **A complete reading.** The `reachCode` of the strict-chain process at `ε₀` never rises along `T`, falls along `T` exactly at configurations that are not chain-recurrent, and is equal at two configurations exactly when each reaches the other by strict chains at every `ε > 0`. This is Conley's fundamental theorem for listed spaces; say in the docstring that on a listed space the chain-recurrent set is the returning set, so the theorem's content is the separation and the passage, not new recurrence.
5. **Wall.** With `≤` chains on `Nat` the same statement fails (row MP2's line: at `ε = 1` the first point returns by chains and not under the law, while `1` is the least positive resolution).
6. **The open calibration.** Row MP2 proved: on listed configurations a separating reading exists exactly where mutual reach has a decision as data, and left open whether a decision as a proposition suffices. Prove the equivalence of these two principles, each quantified over every listed type:
   - (a) for every equivalence relation `R` with `∀ x y, R x y ∨ ¬ R x y`, some `V : S → Nat` has `V x = V y ↔ R x y`;
   - (b) two-valued unique choice: for every `G : S → Bool → Prop` with exactly one value at each point, some `f : S → Bool` has `G x (f x)`.
   From (a) to (b): take `R x y` as "the same value" and read `f` off `V` against the head of the list. From (b) to (a): apply (b) on the listed pairs to get the decision as data, then row MP2's `separating_iff_decided`. State in the docstring that Lean's core does not prove (b), and that this lane does not prove that it does not.

### green: Green's identity on the grid, and Sperner's lemma in two dimensions (core, `Becoming.GridGreen`)

Imports `Becoming.GridFixedPoint` (read it and `CircleAggregation.lean` first: difference pairs `Same`, `plus`, `swap`; `rowSum`, `colSum`, `Flat`, `gridPotential`, `pathSum`, `path_potential`, `boundary_same_of_flat`; `NearGrid`, `turns`, `closed_turns_whole`, `turns_le`, `loop4`, `cellTurns`, `unflat_cell_once`, `side_turns`, `winding_once`).

The stock's path law and two-sides law hold on flat cells. This lane proves the law they are cases of, for any labels, and reads Sperner's lemma off it.

Targets:
1. **The turn of a cell**, for any edge labels `h`, `v`: right then up, less up then right, as a difference pair. `Flat` is every turn alike zero.
2. **Green's identity.** For any labels on the grid `0, …, N`: the sum along the bottom row and up the last column is alike the sum up the first column and along the top row plus the sum of the turns of all `N * N` cells. Choose the summation over cells (rows of columns) so that the induction is on the grid.
3. **The flat case is the stock's law**: `GridFixedPoint.boundary_same_of_flat` follows from target 2 by proof term. State it as a theorem here with the stock statement's type; moving the general law below the stock one is a later fold and not this lane's.
4. **On three places a cell turns by nothing or by one round.** For a near grid into the cycle of three places (every two places are near there), the walk round a cell turns alike `(0, 0)`, `(3, 0)` or `(0, 3)`.
5. **Turning cells and triangles.** Cut each cell by one fixed diagonal into two triangles. A cell that turns has exactly one triangle carrying all three labels; a cell that does not turn has none or two. A finite check over the corner labels.
6. **Sperner's parity on the square.** If the walk once round the boundary turns alike one round, the number of triangles carrying all three labels is odd; stated with the core's own counting, and the signed form (cells turning one way less cells turning the other is one) if it comes with it.
7. **Sperner's lemma on a right triangle.** Labels in three values on the grid points with `x + y ≤ N`, the three corners labelled differently and each side carrying only its two corners' labels: the number of small triangles carrying all three labels is odd. Through target 6, filling the square above the hypotenuse with labels copied along rows from the hypotenuse, so that the filler has no such triangle and the square's boundary walk is the triangle's.

Not claimed: any dimension above two; Sperner's lemma for an arbitrary triangulation.

### brouwer2: a fixed point on the unit square (Mathlib side, `R/lanes/brouwer2/PlaneFixedPoint.lean`)

Imports the core's `Becoming.GridFixedPoint` and Mathlib's topology of `ℝ × ℝ` (compactness of the square, uniform continuity on it, a continuous function on a compact set attains its infimum). The core module's compiled object is in the scratch build folder `/Users/ren/.cache/becoming-lean/scratch/empty-overlay-418b46dc03420e0d`; put it first in `LEAN_PATH`, as `Q/payload/mathlib.sh` does for `KolmogorovCodes`.

Targets:
1. **Nearly a common zero, through the core.** `u`, `v` continuous on the unit square, `u ≤ 0` on the left side and `u ≥ 0` on the right, `v ≤ 0` on the bottom and `v ≥ 0` on the top. For every `ε > 0` some point of the square has `|u| < ε` and `|v| < ε`. The proof must call the core's `GridFixedPoint.zero_or_sign_change_cell` (or `sign_change_cell`): on a grid fine enough that `u` and `v` change by less than `ε / 2` across a step, read the signs of `u` and `v` as the core's integer readings; if no grid point had both small, the quadrant labels would be near at neighbours (the reading that is at least `ε` in size keeps its sign across a step), and the cell with all four quadrants that the core then gives has both readings small at a corner.
2. **Poincaré–Miranda on the square.** Under the same premises `u` and `v` have a common zero in the square (the larger absolute value is continuous on a compact set, attains its infimum, and by target 1 the infimum is zero).
3. **A fixed point.** Every continuous map of the unit square into itself has a fixed point (`u = x − f₁`, `v = y − f₂`).
4. The same on any closed rectangle, if it is short.

Say in the header: this is Brouwer's theorem for the square, proved classically (compactness, the three standard axioms), resting on the core's degree law by proof term; it is not proved here in higher dimension, and the constructive content stays the core's approximate statement.

### pair: a pairing with logarithmic overhead (core, `Becoming.DescriptionPairing`; Mathlib side, `R/lanes/pair/KolmogorovPairing.lean`)

Imports `Becoming.DescriptionComplexity` (read it first: `size`, `word`, `word'`, `word'_succ`, `word'_overhead`, `Overhead`, `Universal`, `silent_where_room`, `room_of_ge`, `chaitin_limit`, `chaitin_limit_word'`), and read `ReadingSchedule.lean` for `kraft_reads`.

Row MP2's self-delimiting pairing `word'` writes the index's length in unary, so its overhead is `2 * size e + 1` and the limit of a sound certifier sits at about twice the certifier's size. Writing the length itself self-delimited brings the overhead to the index's size plus logarithmic terms.

Targets:
1. `word'' e w := word' (size e) (w * 2 ^ size e + e)` (or the form that makes the proofs go through), with `Overhead word'' (fun e => size e + 2 * size (size e) + 1)`.
2. `word''` is one to one in both arguments, in the core if it can be done without an axiom.
3. **The limit at the classical shape.** Under `Universal run U word''`, a sound member `s` outputs nothing on any `n` with `size n + size s + 2 * size (size s) + 1 ≤ n` (through `silent_where_room`), and a closed sufficient bound through `room_of_ge`. Say in the docstring that this is the certifier's own size plus logarithmic terms, the shape of the classical statement for plain complexity, and that a constant alone needs prefix-free complexity, which is not here.
4. **Kraft, the direction the stock lacks, if it lacks it.** Read `ReadingSchedule.kraft_reads` and its neighbours. If the stock does not state that words of length at most `L`, no one a prefix of another, satisfy `Σ 2 ^ (L − length) ≤ 2 ^ L`, prove it here, by proof term from a stock counting law if one fits. If the stock has it, cite it and skip.
5. Mathlib side: `∃ U, Universal codeRun U word''` through row MP2's `KolmogorovCodes.exists_universal_of` (a primitive recursive, one-to-one pairing), and the limit for `K` under it. Private oleans as in `Q/lanes/complexity/compile_codes.sh` and `Q/payload/mathlib.sh`.
