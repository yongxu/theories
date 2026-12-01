# What row MP2 left unproved, each piece in the form now in reach (row MP4, first wave)

*AI-written, 30 November 2026. [Row MP2](../mp2-six-pieces-2026-11-30/README.md) proved six pieces in the forms then in reach and listed what stayed unproved. Ren said: "let's go on to the next step, what stays unproved" ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-go-on-to-what-stays-unproved.md)). This page tells what is now proved for each, and what is still out. Each mathematical statement below is a theorem of the named module, with its premises. A sentence that reads a theorem, or credits a result to the literature, is marked as a reading or a citation; the citations were not checked against the texts.*

**The result in one paragraph.** Eight lanes, each pushing one of row MP2's pieces to its next end. Five new core modules hold 91 theorems, a new section of the stock `CircleAggregation` holds 15 more and row MP2's `GridFixedPoint` gains two, all with empty axiom reports; four Mathlib-side files hold 53, on the three standard axioms. Three of the lanes turned a one-way law into an equivalence (the internal model; observability in its linear form; separation by a propositional decision, calibrated as equivalent to two-valued unique choice). One set a general law under stock ones by proof term: Green's identity under the potential, the path law, the circle obstruction, the nearly fixed point and the exact-potential law for games. One proved a Kraft-type count for every pairing that is one to one on pairs and, from it, that no such pairing has overhead `size e + c` for a constant `c`; the stock limit of a certifier does not call that count. One reaches a classical theorem not found in the pinned Mathlib: Brouwer's fixed point for the unit square and for every nonempty closed rectangle, resting on the core's grid law by proof term.

**How to check.** [payload-scratch-build.json](payload-scratch-build.json) is the joint build of the five new core modules with the core modules this payload edits and their core importers other than the root, thirteen in all (`unclean` empty, every axiom report empty; the queue compiles a module whose bytes changed and restores the others by hash, and the receipt's `ran` list shows which); [env-audit.log](env-audit.log) is the checker's audit of generated constants on the new and the folded modules; [payload-mathlib.txt](payload-mathlib.txt) is the compile of the Mathlib-side files. The core run, the periphery receipts, the render and the gate are the train's ([INSTALL.md](INSTALL.md)).

## What is proved

### 1. The internal model: the other half, an equivalence, and why the list was needed

[`Becoming.InternalModelSufficiency`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/InternalModelSufficiency.lean), core, 27 theorems. Row MP2 proved necessity: a regulator whose sensed value stays fixed runs by one map of its own, and where the blanket detects the world the world is read off that run.

- **Sufficiency.** Take a start whose sensed value is `o` and whose world part is a model's value at its regulator parts. If, along the frozen orbit from that start, the model commutes with the world's step and acting by it keeps the sensed value, then the sensed value is `o` at every step and the world is the model's value at every step (`holds_of_model_along`). Each of the two equations and each of the two starting matches is needed (three walls).
- **An equivalence.** For a detecting blanket whose regulator parts are listed on the window, with their equality decided: the course holds `o` from step one exactly when its sensed value is `o` at step one and some model matches the world at step one and satisfies both equations along the frozen orbit (`held_iff_model_from_one`). The world need not step by itself. The direction from the model holds for every blanket, with no standing premise (`holds_of_model_from_one`).
- **One regulator, two worlds.** Two detecting blankets with the same regulator steps, held at one value, with common regulator parts and a common sensed value at the start: wherever the frozen orbit returns, both worlds return (`both_worlds_return_from_common_start`).
- **Why the list.** Row MP2 built the model as a function only for a listed regulator. Asking for it for every held, detecting regulator with decided equality of its parts is equivalent to asking that, on every state type with decided equality, every single-valued reading of an orbit extend to a function on all states (`held_extension_iff_orbit_extension`), and either gives the limited principle of omniscience (`lpo_of_held_extension`, `lpo_of_orbit_extension`). Plain types suffice: on `Option Nat` states, worlds in `Nat` already give the full principle and worlds in `Bool` the lesser one (`lpo_of_nat_orbit_extension`, `llpo_of_bool_orbit_extension`). Where being on the orbit is decided as data, the function exists by search (`orbitDecoder_reads`).

*Reading.* Holding what one senses and carrying a model of the world along one's own course are one condition, where the regulator is listed. Without a bound, reading the world off the regulator as a function is a non-constructive principle.

### 2. The linear internal model

[`LinearInternalModel`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/LinearInternalModel.lean), Mathlib side, 27 theorems. Over a field, a controller `F` with output `K` *generates* an exosystem's signal when `K (F^t z) = Γ (S^t w)` at every step.

- Under generation, every polynomial that kills the controller's start kills every shifted output of the exosystem (`annihilates_shifted_output`). If `Γ` is observable on the span of the `S^t w`, it kills `w` itself, and the minimal polynomial of `S` restricted to that span divides it (`annihilates_of_observable`, `cyclic_minpoly_dvd`).
- An excited, observed mode is a mode of the controller: if `S w = μ • w` and `Γ w ≠ 0`, then `μ` is a root of every such polynomial, and an eigenvalue of a finite-dimensional controller (`isRoot_of_observed_mode`, `hasEigenvalue_of_observed_mode`).
- Observability on the excited span is exactly the premise: where it fails, a controller that generates the signal has an annihilator of its start that does not kill `w` (`not_observable_iff_shift_witness`). That witness is the shift on output sequences (infinite-dimensional unless the output space is zero: argued in the module, not proved). For one exosystem a scalar controller is a witness as well (`observation_wall`).
- A closed loop with zero error at every step runs its controller by `F` alone, and under exact tracking, an injective input map and the regulator equation along the orbit it generates the needed input (`controller_of_zero_error`, `generates_of_zero_error_tracking`). Walls show that observation, an observed mode and the injective input map are each needed.
- A quarter turn of the plane, started at a nonzero point and observed through one coordinate, cannot be generated by any one-dimensional controller from any start; a two-dimensional one does it.

*Reading.* This is the algebraic core of Francis and Wonham's necessity under exact regulation on one course. Their theorem, with regulation that survives perturbation of the plant, is not proved.

### 3. Perron for a primitive web

[`Representation.PerronPrimitive`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/PerronPrimitive.lean), Mathlib side, 9 theorems. For a nonnegative matrix `M` on `n` kinds with `M^k` positive, `k > 0`, and positive right and left eigenvectors `v`, `w` at one eigenvalue `ρ`:

- every ratio `(M^t x)ᵢ / (ρ^t vᵢ)` is within `(1 − nδ)^(t/k) (hi − lo)` of `(w · x)/(w · v)`, where `lo ≤ x/v ≤ hi` and `δ` is the least entry of the divided power, so the whole sequence settles (`primitive_settles`); such `ρ`, `v`, `w` exist (`exists_primitive_settling`, `primitive_left_eigen`);
- every complex vector killed by a power of `M − ρ` is a multiple of `v` (`primitive_generalized`).

Three walls drop the positive power: the swap does not settle, the identity has a second eigenvector, and a triangular matrix has no positive left eigenvector.

### 4. The tree below its threshold

[`Becoming.TreeSubcritical`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeSubcritical.lean), core, 7 theorems. For kept weight `p` below dropped weight `q`, with `c + p = q`, the share joined to depth `n` lies between `(2q+p)c/(2q²)` and `1` times `(2p/(p+q))^n` (`subcritical_rate`, with row MP2's first-moment bound as the upper side). So the rate is exact up to constants. The limit of the share divided by its rate, and the best lower constant, are not stated.

### 5. Conley on listed spaces, and the open calibration

[`Becoming.ConleyListed`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ConleyListed.lean), core, 18 theorems. Row MP2's chains step within `≤ ε`; the usual definition uses `< ε` and passes to every positive `ε`.

- On listed configurations with a decided total preorder on the scale and `d x y ≤ 0 → x = y`, a positive resolution that isolates the points exists exactly when the scale has a positive value (`isolating_iff_positive`). Given such a resolution and `d x x = 0`, a configuration returns by strict chains at every positive resolution exactly when it returns under the law (`chain_recurrent_iff_returns`). Without a positive value the left side holds of every configuration, vacuously.
- Under the same premises, the strict-chain code at any isolating resolution equals the law's own code, so it does not depend on the resolution; it never rises along the law, falls exactly off the chain-recurrent set and is equal exactly at mutual strict reach at every positive resolution (`strict_code_eq_law`, `listed_complete`). Row MP2's exact-resolution law already gave the code at the closed resolution zero; what is new is the positive strict resolution and the passage.
- With `≤` chains on `Nat` the statement fails at one point of row MP2's three-point line (`closed_line_wall`).
- **The calibration.** Row MP2 left open whether a decision of mutual reach as a proposition suffices for a separating reading. Taken over all listed types of a universe at once, separating every equivalence decided as a proposition (mutual reach among them) is equivalent to two-valued unique choice on listed types (`separation_iff_bool_choice`). Both sides are principles over the whole universe, not statements type by type. So that choice principle suffices for mutual reach; the converse for mutual reach alone is not shown, and whether the principle holds without `Classical.choice` is not settled here.

*Reading.* On a listed space the chain-recurrent set is the returning set, so this is Conley's theorem with its recurrence made trivial; its content here is the separation and the passage.

### 6. Green's identity on the grid, and Sperner in two dimensions

A new section of row MP's [`Becoming.CircleAggregation`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CircleAggregation.lean) (22 declarations, placed there at its owner's yes), two laws in row MP2's [`Becoming.GridFixedPoint`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GridFixedPoint.lean), and [`Becoming.GridSperner`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GridSperner.lean) (19 theorems), all core.

- **Green's identity.** For any difference-pair edge labels on a `w` by `k` rectangle of the grid with its corner at the origin (any other rectangle by shifting the labels), flat or not: bottom then right is alike left then top plus the sum of the turns of the cells (`green_identity`).
- **One law under the others, by proof term.** The stock `strip_same` is now a call of its flat case on a strip one column wide, with its statement unchanged, as is every earlier statement of the module. `strip_same` is the lemma under the potential's first differences. So Green's identity is now under the equivalence of flatness and a potential, the path law, the staircase law and the two-party obstruction on the circle; and through the potential, under the exact-potential law for two-chooser games (`Equilibria.exact_of_flat`). It is also under row MP2's nearly fixed point: the two-sides law `GridFixedPoint.boundary_same_of_flat`, its statement unchanged, is now a call of the flat case on the square (`flat_square_sides`). Its earlier proof went through the path law; row MP's owner asked for one proof, and this is the one kept. The nearly fixed point and the circle obstruction now rest on one law, `flat_rectangle_sides`.
- **On a cycle.** For a near grid into a cycle of at least three places, flat or not, the walk round the boundary is alike the sum of the cell turns (`GridFixedPoint.boundary_cell_sum`). The stock degree law, that with flat cells the walk turns zero times, is now its flat case, with its statement unchanged (`GridFixedPoint.boundary_turns_zero_of_flat`).
- **Sperner.** On three places, with each cell cut by one fixed diagonal: if the boundary walk goes round `w` times, cells turning one way exceed cells turning the other by `w`, and the number of triangles carrying all three labels has the parity of `w` (`square_winding`). On the standard triangulation of the right triangle `x + y ≤ N`, with labels in three values, the three corners labelled differently and each side carrying only its two corners' labels, that number is odd (`triangle_sperner`, with a signed form). Walls: with two corners labelled alike it can be zero, and with the bottom side condition dropped it can be two.

### 7. Brouwer and Poincaré–Miranda on the unit square

[`PlaneFixedPoint`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/fixed-point/PlaneFixedPoint.lean), Mathlib side, 13 stated theorems.

- Two continuous real functions on the unit square, the first not above zero on the left side and not below on the right, the second likewise on the bottom and top, have a common zero (`poincare_miranda_square`). The left condition is needed (`left_side_needed`).
- Every continuous map of the unit square to itself has a fixed point, and so does every continuous self-map of a nonempty closed rectangle (`brouwer_square`, `brouwer_rectangle`).
- The proof calls the core's `GridFixedPoint.zero_or_sign_change_cell` on a fine grid for an approximate zero (`approximate_common_zero`), then uses compactness.

This is Brouwer's theorem for the unit square and for nonempty closed rectangles, classical, on the three standard axioms. The passage to the disk, or to any compact convex set of the plane, is not taken. The constructive content stays the core's approximate statement.

### 8. A pairing with logarithmic overhead, and why not a constant

[`Becoming.DescriptionPairing`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionPairing.lean), core, 20 theorems, and [`KolmogorovPairing`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/description-complexity/KolmogorovPairing.lean), Mathlib side, 4.

- The pairing `word''` writes the index's length self-delimited: its overhead is at most `H(e) = size e + 2·size(size e) + 1`, and total decoders recover both arguments of it and of row MP2's `word'` (`word''_overhead`, `readWord''_word''`, `readWord'_word'`).
- Under a member universal for it, a sound certifier `s` is silent from `H(s) + size(H(s)) + 1` on: its own size plus logarithmic terms, charged once (`chaitin_limit_word''`).
- **The logarithmic terms cannot be dropped.** Every pairing that is one to one on pairs (equal words only from equal index and equal input), with overhead `o`, satisfies a Kraft-type count (`kraft_of_injective_overhead`), so none has overhead `size e + c` for a constant `c` (`no_constant_index_allowance`).
- **Kraft, the direction the stock lacked.** Words of length at most `L`, none a prefix of another, have `Σ 2^(L − length) ≤ 2^L` (`kraft_of_prefix_free`), and feed the stock's reading schedule (`prefix_free_reads`).
- On the Mathlib side the premise is met for Mathlib's partial recursive codes (`exists_universal_word''`).

## What stays unproved

- **Internal model.** Robustness under perturbation of the law, and Francis and Wonham's structurally stable theorem; a finite-dimensional witness for the linear converse in general (`observation_wall` gives one for one exosystem); whether the limited principle as a proposition gives the model as a function.
- **Perron.** The irreducible but imprimitive case in general; simplicity as a root of the characteristic polynomial (its Mathlib module is not built here).
- **Thresholds.** The limit of the share over its rate; thresholds on lattices and the giant component; the tree as a web of kept links by proof.
- **Conley.** Compact metric spaces, a continuous Lyapunov function, attractor–repeller pairs.
- **Fixed points.** The disk and general compact convex sets of the plane; dimensions above two, and with them Kakutani and Nash in general; Sperner's lemma for an arbitrary triangulation.
- **Description complexity.** The least silence threshold; prefix-free complexity and the halting probability; a universal member for all computable functions inside the axiom-free core.

Named for a second wave, not started: a universal member inside the core with halting as a case of the kernel's diagonal; connection below the threshold on webs of bounded degree; the peripheral spectrum of an irreducible web; the tree as a web by proof.

## How it was made

The form in reach for each piece was chosen and frozen first ([NEXT-STEP.md](NEXT-STEP.md), [BRIEF.md](BRIEF.md)). Each lane then had an implementer on GPT Astra, an independent statement reader on Opus (a different model from the writer), a fix pass on the reader's findings, and a confirm read. Two lanes differ: lane tree2 has one read, which found it ready with one low docstring finding; that sentence was reworded and the changed area checked again in the records pass. Lane brouwer2's confirm read is in its `RECORDS-RETURN.md`. The reader then drafted the records and home paragraphs, and the implementer checked those drafts against its Lean. Reads changed the mathematics in several lanes: the internal-model equivalence lost a premise it did not need; the linear lane's walls became walls and its observability premise became exact; the pairing lane gained the obstruction to constant overhead; the Conley lane was told that the stock already gave its code at resolution zero. Each lane's reports are under [`lanes/`](lanes/).

The assembly was then read by two further Opus readers who wrote none of it: the fold as placed, the pointers in row MP2's modules, the registration texts, this page, the hand-over, and the record drafts' pins and evidence sentences ([ASSEMBLY-READ-A.md](ASSEMBLY-READ-A.md), [ASSEMBLY-READ-B.md](ASSEMBLY-READ-B.md)). The first found the fold's three conditions met and every claimed call in the proof bodies; between them they found three false and eight overstated sentences in docstrings, notes, this page and the hand-over, all written or placed by the assembler. All are corrected here. A confirm read by each reader found the corrections right and asked for four more wordings, which are taken too.

After the hand-over, row MP's owner accepted the fold and asked that the stock laws which had gained a second proof have one. That is done as told in section 6: the two-sides law became a call of Green's flat case, the two boundary laws moved from `GridSperner` down into `GridFixedPoint` with the degree law as their flat case, and the two laws of `GridSperner` that restated stock statements were removed. Reader A checked the move against the Lean.

When train TR-30F had landed, main was merged into the branch at the integrator's word (two registration files taken as unions), and the sentence row MP's owner asked for was added to `Equilibria`'s header, pointing to the triangle case with its premises. Reader A read the merge and the sentence, and the build was run again on the merged tree.
