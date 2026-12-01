# What stays unproved after row MP2: the form in reach for each piece (30 November 2026)

*AI-written. Ren, after row MP2: "let's go on to the next step, what stays unproved". This is the dig, as `SIX-NOT-PROVED.md` was for row MP2. Nothing here is built; each "form in reach" is my reading of what the Lean would be. What was read: row MP2's modules and their headers, the definitions they stand on (`Blanket.Blanketed`, `RequisiteVariety.Detects` and `HeldAt`, `Likeness.LLPO`), a sweep of the core for each piece's nearest stock, and which Mathlib modules are built in the main checkout.*

**What the sweep found.**
- The core has no universal machine and no halting law; `Tasks` uses "halting" only for constructor theory's sense.
- Kraft's inequality is there in one direction: `ReadingSchedule.kraft_reads` places items whose weights total at most `2 ^ D`. Whether the other direction (prefix-free words meet the bound) is stated has to be read before anything is added.
- `Likeness.LLPO` is the stock's lesser limited principle; unique choice is named as "not made" in `ProcessRepresentation` and `Likeness`.
- Mathlib at the pin: topology, compactness and Heine–Cantor are built; `LinearAlgebra/Eigenspace/Zero` (the lemma tying a generalized eigenspace to a root's multiplicity), `Analysis/Matrix/Normed` and `Matrix/Irreducible/Defs` are source only; there is no Kraft, Sperner or Brouwer file.

## First wave: clear designs, each a lane (eight)

### A. Internal model: the sufficiency half, and an iff (core, about 150 lines)
- **Form.** On a blanketed law, let `m` send the regulator's parts to a world part, with `nextExternal o a (m (i, a)) = m (frozen b o (i, a))` (the model commutes with the steps) and `nextSensory o a (m (i, a)) = o` (acting by the model keeps the sensed value). Then every start whose sensed value is `o` and whose world part is `m` of its regulator parts holds `o` for ever, and its world course is `m` of the frozen orbit.
- **With row MP2's necessity:** for a world that steps by itself, a listed regulator holds its sensed value exactly where it carries such a model along its own orbit. That is the principle as an equivalence, deterministic and possibilistic.
- **Robust form, nearly free:** two blanketed laws with the same regulator steps have the same frozen map, so one regulator state held against two world laws returns only where both worlds do. The regulator's orbit covers every world it holds against.

### B. A model as a function, without a list, is a limited principle of omniscience (core, about 180 lines)
- **Form.** If every single-valued reading of an orbit extends to a function on all states, then the limited principle of omniscience holds (`LPO`, and so `Likeness.LLPO`). Witness: a state the orbit enters at the first place where a Boolean sequence is true, with a world whose part there records that such a place exists; the function's value at that state says whether one does.
- **The other way, as far as it goes:** where being on the orbit is decided as data, the function exists, by search. From `LPO` as a proposition it does not follow in Lean's core, for the reason form 2 of lane F names (a decision as a proposition is not a decision as data).
- **What it settles.** Row MP2 built the model as a function only where the regulator is listed. This says why: without a bound, the function is a non-constructive principle. It is the calibration beside `listedModel`.

### C. The linear internal model (Mathlib side, about 200 lines)
- **Form.** Over a field, a controller `z ↦ F z` with output `K z` and an exosystem `w ↦ S w` whose needed input is `Γ w`. If `K F^t z = Γ S^t w` at every step, then every polynomial that annihilates `F` annihilates the signal `Γ S^t w`; where `Γ` is observable on the cyclic subspace of `w`, it annihilates `w` under `S`. So the minimal polynomial of the exosystem on what it excites divides every annihilating polynomial of the controller: the controller's dynamics contain the exosystem's modes.
- **What it is.** The algebraic core of Francis and Wonham's necessity under exact regulation. Their structural robustness is not in it.

### D. Perron for a primitive web, through its positive power (Mathlib side, about 200 lines)
- **Form.** For a nonnegative matrix with a positive power: the proportions settle (the full sequence, not only along multiples of the power), and every complex vector annihilated by a power of `M − ρ` is a multiple of the positive eigenvector. Both by applying row MP2's positive-matrix laws to `M ^ k`.
- **Left out.** Simplicity as a root of the characteristic polynomial needs a Mathlib module that is not built; it waits for a Mathlib build, as the complexity file's checker does.

### E. The tree below its threshold: the exact rate (core, about 150 lines)
- **Form.** For `p < q`, with `c + p = q`: `(2q + p) · c · (2p)^n · whole n ≤ 2q² · reached n · (p+q)^n`. With row MP2's first-moment bound this puts the share between `(2q+p)(q−p)/(2q²)` and `1` times `(2p/(p+q))^n`: the rate is exact, with explicit constants.
- **How.** The quantity `(2p/(p+q))^n / share` grows by at most `(2p/(p+q))^(n+1) / (4 − 2p/(p+q))` a level; summed, it stays bounded. I checked the algebra by hand; the denominator comes out as `2q²`.

### F. Conley on listed spaces: the passage ε → 0, and the open calibration (core, about 300 lines)
- **Form 1.** On listed configurations with a distance that is zero only on equal configurations, into a scale with a decided total order: there is a positive resolution below which the chain readings are the law's own. So a configuration returns by chains at every positive resolution exactly when it returns under the law, and `reachCode` at that resolution never rises, falls strictly off the chain-recurrent set and separates its components. That is Conley's theorem for listed spaces, where the chain-recurrent set is the returning set.
- **Form 2.** Row MP2 left open whether a decision of mutual reach as a proposition suffices for a separating reading. It does exactly where two-valued unique choice holds on listed types: the two are equivalent, by a short argument each way. Lean's core does not prove unique choice, so this names the principle and does not settle it.

### G. Green's identity on the grid, and Sperner in two dimensions (core, about 450 lines)
- **Form 1.** For any edge labels on the grid, flat or not: the sum along the bottom and right sides is alike the sum along the left and top sides plus the sum over the cells of each cell's turn. Row MP2's two-sides law is its case where every turn is zero, so the general law goes below it (rule 4).
- **Form 2.** On three places every cell turns by zero or by one whole round, and a cell that turns carries all three labels with one of its two triangles carrying all three. So for labels on the triangulated grid whose boundary walk goes round once, the triangles carrying all three labels, counted with sign, sum to one; in particular their number is odd. With the Sperner boundary condition on a right triangle (filled out to the square by a filler that has no such triangle) this is Sperner's lemma in two dimensions, parity included.

### H. Brouwer and Poincaré–Miranda on the unit square (Mathlib side, about 400 lines)
- **Form.** Two continuous real functions on the unit square, the first not above zero on the left side and not below on the right, the second likewise on bottom and top, have a common zero. So every continuous map of the unit square to itself has a fixed point.
- **How.** If no grid point had both values small, the sign labels on a fine grid would be near at neighbours (the large value keeps its sign across a step, by uniform continuity), and the core's `zero_or_sign_change_cell` gives a cell with all four quadrants, where both values are small after all. So the infimum of the larger absolute value is zero, and compactness gives the zero.
- **What it is.** Brouwer's theorem in the plane, classical, resting on the core's degree law by proof term. The pinned Mathlib has no Brouwer.

### I. A pairing that brings the limit to the classical shape (core about 150 lines, Mathlib side about 60)
- **Form.** `word''` writes the index's length self-delimited and then the index: overhead `size e + 2 · size (size e) + 1`. A sound certifier is then silent wherever `size n + size s + 2 · size (size s) + 1 ≤ n`: its own size plus logarithmic terms, which is the shape of the classical statement for plain complexity.
- **Beside it,** if `ReadingSchedule` lacks it: prefix-free words of lengths at most `L` satisfy `Σ 2^(L − length) ≤ 2^L`.

(Nine letters, eight lanes: A and B are one lane, on one module.)

## Second wave: larger, each wants its design reviewed first

- **J. A universal member inside the axiom-free core** (core about 700 lines, Mathlib side about 200). A family of codes for the μ-recursive functions with a fuelled evaluator, and one further constructor that runs its input as a code. Universality then holds by construction, invariance and the limit hold for a real universal member, and the halting question becomes a case of the kernel's diagonal law. On the Mathlib side the family is shown to be exactly the partial recursive functions. Still unproved after it: Kleene's theorem inside the core, that the family without the extra constructor already has a universal member.
- **K. Below the threshold on any web of bounded degree** (core, about 400 lines). Where every node has at most `d` links, the share of configurations joining a start to distance `n` is at most `d (d−1)^(n−1)` times the kept share to the `n`. On the square lattice this is the lower half of the threshold window (no long connection below one third).
- **L. The peripheral spectrum of an irreducible web** (Mathlib side, about 300 lines): an eigenvalue on the circle of the rate has an eigenvector whose moduli form the positive eigenvector (Wielandt's lemma, first half).
- **M. The tree as one of `WebEnsembles`' webs, by proof** (core, about 300 lines), so that Harris and the kept-share law apply to it by proof term.

## Still out of reach after both waves

- **Conley on compact metric spaces.** Chain recurrence, attractor–repeller pairs and a continuous Lyapunov function: new topology of about 1,500 lines with little to join.
- **Fixed points above two dimensions**, and with them Kakutani and Nash beyond two by two. The route is Sperner's lemma in every dimension on Kuhn's triangulation of the cube, about a thousand lines, then compactness as in H.
- **The supercritical side on a lattice** (Kesten's one half, the giant component). Needs planar duality or exploration arguments.
- **Francis and Wonham's structural robustness**, and Conant and Ashby's optimality in its entropy form.
- **Prefix-free complexity and the halting probability**; the incompleteness reading needs J first.
- **The exact modulus of the second eigenvalue** is not a target: it has no closed form.

## How it would run

Opus is at its weekly limit until 5 December. So: the frozen targets and every decision on Fable (this session); implementers on GPT Astra through `cx`, which Ren has said to use more for implementing; readers on Sonnet, one per lane, with the reader never the model that wrote the Lean. One build at a time through the guarded queue. First wave: 8 implementers on Astra, 8 readers on Sonnet (about 250 thousand Claude tokens each, so about 2 million), fix passes on Astra, the assembly here. A new row, claimed before any build.
