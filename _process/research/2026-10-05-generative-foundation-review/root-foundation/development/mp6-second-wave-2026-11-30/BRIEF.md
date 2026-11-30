# Brief for the lanes of row MP6 (30 November 2026)

*AI-written.*

## What we are doing

The project (`<the repository root>`, see `AGENTS.md`) maps 道理 / wisdom: the invariants of how open adaptive systems persist, go blind, lock and compose across scales. It proves them in Lean 4, so that humans and AI share one checkable ground. Rows MP2 and MP4 proved pieces of mathematics the map lacked (an internal-model law, the Perron root's gap, a critical weight on the binary tree, Conley's split, a nearly fixed point on the grid and Brouwer on the square, description complexity with the limit of a sound certifier) and listed what stayed unproved. Ren said: "let's go on to the next step, what stays unproved".

Row MP6 takes the second wave row MP4 named: each piece **in the strongest form that can be proved**, saying plainly what is still out. A scout swept the stock for each piece first; its report is in `R/scouts/` and your lane's section below was frozen from it.

The aim is not more Lean. It is Lean whose statements say what we mean and join laws already there. A theorem that calls an existing law, or makes one its case, is worth more than an island. Constructive principles and sharp obstructions count most. A wall is a witness that a premise is needed.

## Where things are

- `W` = `.claude/worktrees/mp6-second-wave-20261130`, a git worktree on branch `claude/mp6-second-wave-20261130`, cut from main after rows MP2 and MP4 landed. **Read the stock there.**
- `WL` = `W/experiments/integrated-correction/general-framework/generative-basis/lean`. Core modules are in `WL/becoming/Becoming/`.
- `ML` = `experiments/integrated-correction/general-framework/generative-basis/lean`, the main checkout's Lean folder. Only it has the built Mathlib (`.lake`).
- `R` = `tmp/mp-wave2-2026-11-30`. Your lane folder is `R/lanes/<lane>/`. The scouts' reports are `R/scouts/*.md`.
- `Q3` = `tmp/mp-round3-2026-11-30`, row MP4's folder: its lanes hold finished modules, reports and reads to take the manner from.

## Rules for every lane

- **Sweep first.** Your scout's report lists what exists; read it, then check the stock yourself before writing a theorem: by name, by the shape of the statement, in the records (`W/theories/becoming/results/records/`). If it is already proved, cite it and do not reprove it.
- **Write only inside `R/lanes/<lane>/`.** Edit no file of the repository or of any worktree. Run no git command that changes anything. Do not commit.
  - Core modules go at `R/lanes/<lane>/overlay/Becoming/<Name>.lean`.
  - Mathlib-side files go at `R/lanes/<lane>/<Name>.lean` (or under a folder that mirrors the package path, as your lane says).
- **Lean runs go only through the guarded runner**, one at a time, about 30 runs per lane at most. It waits for free memory and for a slot in a queue the whole machine shares; a wait of minutes is normal, because this Mac is heavily loaded and ran out of memory this morning. If it exits 75, nothing ran: keep writing and try again later. Never run a bare `lake`, `lake build`, a core run, the gate or a test suite. Run a build in the foreground and wait for it; never start a second copy of a run that is alive.
  - Core: `R/build_core.sh R/lanes/<lane>/overlay Becoming.<Name> > R/lanes/<lane>/build.json 2> R/lanes/<lane>/build.err`. It prints one JSON object and must end with `"unclean": []` and `"with_axioms": {}` for your module. Several modules of one overlay can be named in one run.
  - Mathlib side: `cd ML && R/mpq.sh lake +leanprover/lean4:v4.30.0-rc2 env lean <file>`. Always name the toolchain. If your file imports a module that is not built in `ML/.lake`, compile that module to a private olean under your lane folder with `lean -o` and put that folder first in `LEAN_PATH` (see `Q3/assembly/mathlib.sh` for how). Write nothing into `ML/.lake`.
- **Core modules use only `Init` and the core's own modules**: no Mathlib, and no `propext`, `Classical.choice` or `Quot.sound` in any declaration. `simp`, `omega`, `decide` and `funext` often bring one in; the build prints it. Use term proofs, `rw`, `cases`, `induction`, `calc`, and the lemmas in `WL/becoming/Becoming/Prelude.lean` and `CoreHelpers.lean`. Recursion is structural (on fuel, on a list, on a datatype); well-founded recursion and `decreasing_by` are to be avoided. `rw [f]` with a recursive `f` that has an instance argument can generate a constant on `Quot.sound`: use `change` to the definitional step instead. Where a statement needs a classical principle, prove what holds without it and name the remainder.
- **A core module must not import an instance or application module.** The lists `INSTANCES` and `APPLICATIONS` in `WL/becoming/check_becoming.py` name them (`Becoming.Hexagrams` and others). The scratch build does not check this; you must.
- **Mathlib-side files** may use the three standard axioms and must not use the keyword `private`.
- No `sorry`, no `axiom`, no warnings. Never weaken a statement silently.
  - If a frozen target is false, do not just narrow it. Find the form that holds and push it to its end: the exact condition, an iff, or the witness that stops it. Report the original with its counterexample.
  - If a target resists after honest effort, stop and report it as not proved, with the obstacle.
- **Do not change a stock module** unless your lane's section says so in words. Where it does, every earlier statement of that module stays byte-identical and in order; you add declarations and may change a proof body only where the lane names it.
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

### perron3: the peripheral spectrum of an irreducible nonnegative web (Mathlib side, `R/lanes/perron3/Representation/PerronIrreducible.lean`)

Scout's report: `R/scouts/piece3-peripheral-spectrum.md`. Read it first: it lists the stock statements you call, with lines, and the Mathlib lemmas it verified at the pin.

The stock: `WL/representation/Representation/Perron.lean`, `PerronGap.lean`, `PerronPrimitive.lean` give, for a nonnegative real matrix with a positive power, a positive eigenvector at the rate, its uniqueness, a positive left eigenvector, strict dominance with a gap, settling, and the generalized eigenspace at the rate as one line. Their headers say the irreducible but imprimitive case (the cyclic structure of the peripheral spectrum) is not proved. This lane proves it in the form in reach: Wielandt's phase lemma and the exact closed-walk condition. Write over `ℂ` in the stock's manner (`M.map ((↑) : ℝ → ℂ) *ᵥ z = μ • z`; `fun i => (v i : ℂ)`).

Module `Representation.PerronIrreducible`, namespace `Becoming.Representation.PerronIrreducible`. Imports: `Representation.PerronPrimitive`, `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`, `Mathlib.Analysis.Complex.Order`, and `Mathlib.Data.Int.GCD` only if you use it. No other Mathlib import without checking that its `.olean` exists under `ML/.lake/packages/mathlib/.lake/build/lib/lean/`.

**Runner (the only way to run Lean in this lane):** `R/mpq.sh R/lanes/perron3/run.sh file` compiles your file with warnings as errors; `R/mpq.sh R/lanes/perron3/run.sh axioms` prints the module's axioms (run it once the file compiles; only `propext`, `Classical.choice`, `Quot.sound` are allowed). Do not use `private`.

Setting: `{ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]`, `M : Matrix ι ι ℝ`. The premise of irreducibility is Mathlib's `M.IsIrreducible` (it includes nonnegative entries). Give its spelled-out reading as a lemma by a call of `Matrix.isIrreducible_iff_exists_pow_pos` (`(∀ i j, 0 ≤ M i j) ∧ ∀ i j, ∃ k, 0 < k ∧ 0 < (M ^ k) i j`), and state the main theorems under `M.IsIrreducible`; helper lemmas may take the spelled-out premises. Write `ρ` for `rate (step M)`.

Targets:
1. **A positive power of `1 + M`.** For irreducible `M`, some `N > 0` has every entry of `(1 + M) ^ N` positive. (The scout's route: `(M ^ r) i j ≤ ((1 + M) ^ a) i j` for `r ≤ a`, by induction on `a`; no binomial theorem.)
2. **Perron's vector for an irreducible web, by calls at `1 + M`** (no new compactness argument): `0 < ρ`, a positive `v` with `M *ᵥ v = ρ • v` (`exists_pos_eigen_of_primitive`, `rate_eq_of_eigen`); every nonnegative nonzero eigenvector has eigenvalue `ρ` and is a positive multiple of `v` (`pos_eigen_unique_of_primitive`); a positive left eigenvector at `ρ` (`primitive_left_eigen`); and every complex `u` killed by a power of `M.map ↑ - (ρ : ℂ) • 1` is a multiple of `v` (`primitive_generalized`). Each is a call of the named stock theorem at `1 + M`.
3. **The equality case of the triangle inequality for a finite complex sum**, stated on its own: for nonnegative reals `a j` and complex `z j` with `s = ∑ j, a j • z j`, if `‖s‖ = ∑ j, a j * ‖z j‖` then for every `j` with `0 < a j`, `(‖s‖ : ℂ) * z j = (‖z j‖ : ℂ) * s` (or the equivalent form you find cleanest; say which). The scout did not find this in Mathlib at the pin; check again before proving it.
4. **Wielandt's phase lemma.** If `M.map ↑ *ᵥ u = lam • u`, `u ≠ 0` and `‖lam‖ = ρ`, then some `c > 0` has `‖u i‖ = c * v i` for all `i` (so no `u i` is zero), and wherever `0 < M i j` the unit phases satisfy `u j / ‖u j‖ = (lam / ρ) * (u i / ‖u i‖)`. (Route: `ρ |u| ≤ M |u|` entrywise; pairing with the positive left eigenvector forces equality; uniqueness from target 2; then target 3.)
5. **The exact condition, at one kind `i₀`.** For `ω : ℂ`: `(‖ω‖ = 1 ∧ ∃ u, u ≠ 0 ∧ M.map ↑ *ᵥ u = ((ρ : ℂ) * ω) • u) ↔ ∀ ℓ, 0 < (M ^ ℓ) i₀ i₀ → ω ^ ℓ = 1`. In words: `ρ ω` is an eigenvalue on the circle of radius `ρ` exactly when `ω ^ ℓ = 1` for every length `ℓ` of a closed walk at `i₀`. Then the peripheral spectrum: for `lam : ℂ`, `(‖lam‖ = ρ ∧ ∃ u ≠ 0, eigen at lam) ↔ ∃ ω, lam = ρ * ω ∧ ∀ ℓ, 0 < (M ^ ℓ) i₀ i₀ → ω ^ ℓ = 1`. And the two-length corollary: closed-walk lengths `a`, `b` at `i₀` give `ω ^ Nat.gcd a b = 1` for every such `ω`.
6. **Rotation and one line at each peripheral eigenvalue.** For `ω` meeting the closed-walk condition, with `φ` its phases (`D = Matrix.diagonal φ`; avoid `Matrix.inv`, use the diagonal of `φ⁻¹`): (a) every eigenvector `z` of `M.map ↑` at `μ` gives the eigenvector `fun i => φ i * z i` at `ω * μ`, nonzero where `z` is, so the spectrum is carried to itself by multiplication by `ω`; (b) every complex `u` killed by a power of `M.map ↑ - ((ρ : ℂ) * ω) • 1` is a multiple of `fun i => φ i * (v i : ℂ)`.
7. **The primitive case as a corollary of target 5.** If moreover some `M ^ k` with `k > 0` is entrywise positive, the only `ω` meeting the closed-walk condition is `1`. Say in the docstring that the stock `PerronGap.primitive_dominance` already gives strict dominance with a computable gap, which this corollary does not; do not reprove it and do not re-route it.
8. **Walls.** (a) The stock `PerronGap.swap2` is irreducible, `-1` meets the closed-walk condition (you will need that odd powers of `swap2` are `swap2` and even ones `1`), so by target 5 `-1` is a peripheral eigenvalue: the stock `swap_wall`'s eigenvalue as a case. (b) Irreducibility is needed in target 2: the `2 × 2` identity is not irreducible and has two independent eigenvectors at its rate (call `PerronGap.identity_wall`). (c) Irreducibility is needed in target 5: the `3 × 3` matrix `!![0,1,0; 1,0,0; 0,0,1]` is nonnegative with the ones as a positive eigenvector at its rate `1`, has the eigenvalue `-1` of modulus the rate, and a closed walk of length `1` at the third kind while `(-1) ^ 1 ≠ 1`. Each wall meets every premise except the one it drops.
9. **One cycle through every kind.** For the cyclic shift on `Fin (n + 1)` (the matrix with a one from each kind to the next): it is irreducible, its rate is `1`, the closed walks at `0` have exactly the lengths that are multiples of `n + 1`, and so `ω` is peripheral exactly when `ω ^ (n + 1) = 1`, by a call of target 5. In the docstring, mark as a recognition, not a proof term, that this is the case where row RS's stored `ResidueSpectrum.compEigen_iff` (a deterministic law on a finite space) meets this law: that file is stored text, not in the build, so nothing calls it.
10. **The bridge to Mathlib's primitivity.** `Matrix.IsPrimitive M ↔ (∀ i j, 0 ≤ M i j) ∧ ∃ k, 0 < k ∧ ∀ i j, 0 < (M ^ k) i j` (Mathlib's own `isPrimitive_iff`, restated so that the stock theorems' spelled-out premise is seen to be Mathlib's).

Not asked, and to be said as not proved in the header: the period as the gcd of all closed-walk lengths and the count of exactly that many peripheral eigenvalues; the cyclic block form; simplicity as a root of the characteristic polynomial; the reducible case; Gelfand's formula; that an irreducible web whose only peripheral `ω` is `1` has a positive power.

If a target resists, finish the others first and report it with the obstacle. Targets 2, 4 and 5 are the core of the lane; 9 is the first to drop.

### halt: halting as a case of the kernel's diagonal, and a core family with a member universal under `word''` (core, `Becoming.HaltingGap` and `Becoming.SchemeFamily`)

Scout's report: `R/scouts/piece1-universal-member.md`. Read it first: it quotes the stock statements with lines (`Kernel/Diagonal.lean`, `DescriptionComplexity.lean` with its `toy` family, `DescriptionPairing.lean`), shows three stock examples of "a case of the kernel's diagonal by proof term" to take the manner from (`LobDerivability.diagonal_unrepresentable` above all), and gives its design A′ in detail with the pitfalls.

What the row wanted and what is in reach. The aim was a model of computation in the axiom-free core that carries a universal member, with the halting obstruction as a call of the kernel's diagonal, not proved again. The scout found: the halting obstruction needs no model at all (it is `Kernel.Diagonal.claims_gap` read at "member `e` halts on `x`", for every family, with no premise); a self-interpreter written in a model with no reflection primitive is out of reach this wave. So this lane proves the halting forms for any family under named closure premises, and then meets those premises in one core family whose universal member is a primitive (it reads a word and runs the member the word names, as index `0` of the stock `toy` does). **Every docstring and the header must say that plainly**: "a member universal under `word''`" is accurate, since it meets the defined predicate `Universal`; "a universal program", "an interpreter written in the model", "Turing's universal machine" and "Kleene's normal form" are not, and must not be said or suggested.

Both modules go in one overlay: `R/lanes/halt/overlay/Becoming/HaltingGap.lean` and `R/lanes/halt/overlay/Becoming/SchemeFamily.lean`. Build both in one run: `R/build_core.sh R/lanes/halt/overlay Becoming.HaltingGap Becoming.SchemeFamily > R/lanes/halt/build.json 2> R/lanes/halt/build.err`.

**Module `Becoming.HaltingGap`** (imports `Becoming.DescriptionComplexity` and `Becoming.Kernel.Diagonal`). For any `run : DescriptionComplexity.Family`:
1. `Halts run e x : Prop := ∃ y, Computes run e x y`.
2. `halts_gap (run) : ¬ ∃ g, ∀ x, Halts run g x ↔ ¬ Halts run x x`, as a call of `Kernel.Diagonal.claims_gap` with no premise (not `FuelMonotone` either). In words: the inputs `x` on which member `x` does not halt are the halting set of no member.
3. `no_zero_set_of_unhalted`: under the gate premise `∀ d, ∃ g, ∀ x, Halts run g x ↔ Computes run d x 0`, no member `d` has `∀ x, Computes run d x 0 ↔ ¬ Halts run x x`. No `FuelMonotone`, no totality. Its proof calls target 2.
4. `no_halting_decider`: under `FuelMonotone run` and the gate premise, no member `d` has `∀ x, (Computes run d x 0 ∨ Computes run d x 1) ∧ (Computes run d x 1 ↔ Halts run x x)`. Its proof calls target 3.
5. `no_universal_halting_decider`: with also `Universal run U pair` and the diagonal premise `∀ d, ∃ d', ∀ x y, Computes run d' x y ↔ Computes run d (pair x x) y`, no member decides `v ↦ Halts run U v` in the same 0/1 sense. Its proof calls target 4.
6. `succ_moves : Kernel.Diagonal.Moves Eq Nat.succ` (from the stock `Becoming.succ_ne_self`).
7. `universal_no_total_table`: under `FuelMonotone run`, the half of universality `∀ e w x, Computes run e w x → Computes run U (pair e w) x`, and a member `g` with `∀ x y, Computes run U (pair x x) y → Computes run g x (y + 1)`: there is no `T : Nat → Nat → Nat` with `∀ e x, Computes run U (pair e x) (T e x)`. Its proof calls `Kernel.Diagonal.gap_unsaid succ_moves`. State the premises as exactly the halves used.
8. `universal_diverges_at`: under the same premises, `¬ Halts run U (pair g g)`: the universal member halts at no value on an exhibited word. Say in the docstring that this is the kernel's `Moves Eq Nat.succ` at one point (through `succ_moves`), and that it is the constructively stronger form (a table is data; from `∀ v, ∃ y, …` no table is formed without choice).
9. Walls. `gate_needed`: the family `fun e _ _ => some e` is `FuelMonotone` and has a member deciding the diagonal halting set in the sense of target 4, so the gate premise cannot be dropped. `succ_after_needed`: the family `fun _ _ _ => some 0` is `FuelMonotone`, has a member universal under every pairing and a total table, so the member `g` of targets 7 and 8 cannot be dropped. Each wall meets every premise except the one it drops.

**Module `Becoming.SchemeFamily`** (imports `Becoming.HaltingGap` and `Becoming.DescriptionPairing`): the scout's design A′, a family on numbers with no inductive type of codes. Take its design and pitfalls from the report (index `mk t a b := word'' a b * 2 ^ 4 + t`; a decode lemma `readIdx (mk t a b) = (t, a, b)` for `t < 16` from `readBlock_pack` and `readWord''_word''`; the step takes the previous-fuel function `rest` and every inner call goes to `rest`, as in `toyStep`; zero tests by `match` on `0 | _ + 1`, not `if`).
10. The definitions, `scheme : Family`, and `scheme_mono : FuelMonotone scheme`.
11. `scheme_universal : Universal scheme selfIndex word''`, where `selfIndex` is the index of the primitive that reads its input by `readWord''` and runs the member named there.
12. What each index computes, each an iff on `Computes scheme …`: zero, successor, identity, the two parts of a word (`readWord''`), pairing (`word''` of two members' outputs), composition, and unbounded search (on input `word'' x k`: the least `k + n` at which the member gives `0`, the member giving a nonzero value at every `k + j` below; state it as the scout's iff or a cleaner equivalent, and say which). Then primitive recursion as the last target of the lane; **it is the first to drop**: if you drop it, say so, and nowhere call the family "closed under the partial recursive schemes" (say "closed under composition, pairing and unbounded search").
13. The premises of `HaltingGap` met for `scheme`: the gate (`comp (search left) (pair id zero)` in the scout's notation gives `0` at input `0` and halts nowhere else), the diagonal precomposition, and the member `g` (successor after the universal member after the diagonal word).
14. The instances, each a call of the `HaltingGap` theorem with no premise left: no member of `scheme` decides whether member `x` halts on `x`; none decides the halting of `selfIndex`; `selfIndex` halts at no value on an exhibited word; and `chaitin_limit_word''` at `scheme_universal` (a sound certifier in this family is silent from its index overhead on: `Sound` is the only premise left).

The header of `SchemeFamily` says, besides what is proved: the universal member is a primitive; no member built from the other indices is shown universal; that the family computes exactly the partial recursive functions is not proved in either direction; Rice's theorem and the recursion theorem are not stated.

Tests: one computed value per index kind by `rfl` or `decide` on small inputs, if they stay axiom-free (the build tells you); each wall meets every premise except the one it drops.

A second stage, on the Mathlib side (the halting forms at Mathlib's partial recursive codes), will be given to you after this stage is read. Do not start it.

### web: connection below the threshold on webs of bounded degree (core, `Becoming.WebSubcritical`)

Scout's report: `R/scouts/piece2-4-webs-and-tree.md`, the part on piece 2. Read it first: it gives the exact stock definitions (`WebEnsembles.keptThreshold`, `KeptReach`, `kept_reach`, `kept_connected`; `Typicality.courses`, `weight`; `Correlation.entry`, `mass_succ`; `Weighted.mass`; `SurvivingDraws.mass_any_le`; `Flow.total_swap`; `ConditionalWeights.mass_le_of_entries`), the stock neighbour to copy the shape of (`VotedElimination.survivors_first_moment`), a proof route for each target and the pitfalls.

In `WebEnsembles` a web is `ups : α → List (α × Nat)`: each `(a, i) ∈ ups b` is a link into `b` from `a`, kept under a course `w : List Bool` where `Correlation.entry w i = true`. Nothing in the stock ties links to steps one to one: two links may share a step. The stock proves that connection events are positively correlated and rise with the kept share, for every finite web, and says it has no threshold for a whole web. `TreeThreshold` proves a first-moment bound on the binary tree with its own ensemble. This lane proves the first-moment bound for every web of bounded degree: below the kept share `1/Δ` reach falls geometrically with distance, and the weighted number of formations reached is bounded whatever the size of the web.

Module `Becoming.WebSubcritical`, at `R/lanes/web/overlay/Becoming/WebSubcritical.lean`; imports `Becoming.WebEnsembles` and what else it needs of `Becoming.SurvivingDraws`, `Becoming.Flow`, `Becoming.ConditionalWeights` (check each against `INSTANCES` and `APPLICATIONS`). Change no stock module.

Frozen definitions (keep these shapes; another lane proves them of the tree's web):
- `OneLink ups : Prop := ∀ a b a' b' i, (a, i) ∈ ups b → (a', i) ∈ ups b' → (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')`: a step keeps one link, or one link and its reverse.
- `exactly ups w s₀ : Nat → α → Bool`, at `0` the start `s₀ b`, at `n + 1` "gives at step `n + 1` and not at step `n`" under `Law.orbit (keptThreshold (fun _ => 1) ups w) s₀`: the formation is at kept distance exactly `n`.

Targets:
1. **The cylinder law of independent steps.** For a list of positions `is` with `Distinct is`: `mass (courses N) (weight p q) (fun w => is.all (entry w)) * (p + q) ^ is.length ≤ p ^ is.length * (p + q) ^ N`, with equality where also every member is below `N`. (The scout's route: induction on `N` through `Correlation.mass_succ`, splitting positions into `0` and the rest shifted down.) Say that `Correlation.mass_entry_zero` is its case of one position on one step, if that is so by statement; call it or be called by it only if it is natural.
2. **The shortest kept chain.** From `exactly ups w s₀ n b = true`: a chain `a₀, …, aₙ = b` of `n` links kept under `w`, with `aₖ` at kept distance exactly `k`, so through distinct formations; under `OneLink ups` its positions are distinct. Constructive, no well-founded recursion.
3. **The first-moment equality** over a listed set of chains, in the shape of `VotedElimination.survivors_first_moment`: the weighted count of kept chains equals the sum over chains of each chain's kept mass; where each listed chain has `n` distinct positions below `N`, that is `cs.length * p ^ n * (p + q) ^ N` after multiplying by `(p + q) ^ n`.
4. **Reach at distance `n` falls like `(Δ p / (p + q)) ^ n`.** Target form, native to `ups`: `(∀ a, (ups a).length ≤ Δ) → OneLink ups → mass (courses N) (weight p q) (fun w => exactly ups w s₀ n b) * (p + q) ^ n ≤ (Δ * p) ^ n * (p + q) ^ N`. Source form: with an out-list `downs : α → List (α × Nat)` covering the links (`∀ a b i, (a, i) ∈ ups b → (b, i) ∈ downs a`), `∀ a, (downs a).length ≤ Δ`, `OneLink ups`, and the starts listed in `srcs` (`s₀ a = true → a ∈ srcs`): the event that some formation is at kept distance exactly `n` weighs, times `(p + q) ^ n`, at most `srcs.length * (Δ * p) ^ n * (p + q) ^ N`. State the event so that it needs no list of all formations if you can (the scout suggests the `any` over forward chains); say exactly what you state.
5. **The weighted number of formations reached is bounded, whatever the size of the web.** With `c + Δ * p = p + q`, the source-form premises, and `Distinct all`: for every step `t`, `c * total all (fun b => mass (courses N) (weight p q) (fun w => Law.orbit (keptThreshold (fun _ => 1) ups w) s₀ t b)) ≤ srcs.length * (p + q) * (p + q) ^ N`. Then its corollary for connection by a chain of any length, where every formation is listed, through `kept_connected`. This says something only where `Δ * p < p + q`. It is a finite statement for each web and each `N`; do not call it the absence of a giant component.
6. **Walls**, by `decide` on webs of at most four steps. Degree: a web where the bound of target 4 fails once a link count exceeds the claimed `Δ` (the scout's star with three leaves). One link per step: two links sharing a step, with the degree premise met, where the bound fails (the scout's path with both links on step `0`). Each wall meets every premise except the one it drops.

Not asked, and to be said as not proved in the header: a giant component; a critical kept share on a lattice; a lower bound or floor on general webs above `1/Δ` (false for a path); the sharp count `Δ (Δ - 1) ^ (n - 1)` for webs listed with their reverse links; a comparison by coupling with a tree; limits in `N` or in the web's size.

Order: 1, 2, then 4 (target form first), 6, 3, 5. If target 5 resists, report where; targets 1, 2 and 4 are the core of the lane.

### tree: the binary tree as a web of kept links, by proof (core, `Becoming.TreeWeb`)

Scout's report: `R/scouts/piece2-4-webs-and-tree.md`, the part on piece 4. Read it first: it gives the exact stock definitions (`TreeThreshold.Tree`, `weight`, `joined`, `branches`, `graft`, `confs`, `whole`, `reached`, `mass_succ`, `mass_branches`; `Typicality.courses`, `weight`; `ConditionalWeights.courses_add`, `mass_joinMap`, `mass_map`, `weight_append`; `Correlation.mass_succ`, `entry`; `WebEnsembles.keptThreshold`, `KeptReach`, `kept_reach`, `kept_share_mono`, `ensemble_correlate`), a route for each target and the pitfalls.

`TreeThreshold`'s header says: "The tree as a kept-links web of `WebEnsembles` (`keptThreshold`, `kept_connected`) is a recognition, not a proof: it would need the configurations coded as courses of `2^(n+1) − 2` steps". This lane gives that coding by proof, so that the web's laws hold of the tree by proof term.

Module `Becoming.TreeWeb`, at `R/lanes/tree/overlay/Becoming/TreeWeb.lean`; imports `Becoming.TreeThreshold` and `Becoming.WebEnsembles`. Change no stock module. This is stage one; a second stage (the tree's first-moment bound as a call of the web's bound of lane `web`) will be given to you when both lanes are read.

Targets:
1. **The coding keeps every mass.** `len 0 = 0`, `len (n + 1) = (len n + 1) + (len n + 1)` (never write `2 ^ (n + 1) - 2` in a statement), `code : Tree → List Bool` with `code (node a l b r) = (a :: code l) ++ (b :: code r)`, and for every event `E : List Bool → Bool`: `mass (Typicality.courses (len n)) (Typicality.weight p q) E = mass (confs n) (TreeThreshold.weight p q) (fun t => E (code t))`. By induction on `n` for all `E` at once (the scout's route). No `List.Perm` statement is asked.
2. **The tree's web.** The depth-`n` binary tree as `treeUps n : F → List (F × Nat)` in `WebEnsembles`' sense, with links pointing from a child to its parent and the leaves as the start, each link on its own position under the coding. Choose the formations `F` (the scout suggests paths from the root) so that target 3 goes by one recursion. Prove of it, as explicit statements: every formation has at most two links in (`∀ a, (treeUps n a).length ≤ 2`), and a step keeps one link (`∀ a b a' b' i, (a, i) ∈ treeUps n b → (a', i) ∈ treeUps n b' → (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')`; write the statement in exactly this shape).
3. **Being joined is the root's reach.** For every configuration `t` of depth `n` (`Full n t`, or `t ∈ confs n`): `joined t = Law.orbit (keptThreshold (fun _ => 1) (treeUps n) (code t)) leaves n root` (the scout's hardest step; its advice is to show that both sides obey one recursion). And the root is not reached before step `n`: for `m < n` that orbit is `false` at the root, on every course.
4. **The tree's ensemble is the web's, by proof.** `reached p q n = mass (Typicality.courses (len n)) (Typicality.weight p q) (fun w => Law.orbit (keptThreshold (fun _ => 1) (treeUps n) w) leaves n root)`, and `whole p q n = (p + q) ^ len n`.
5. **A web law read on the tree.** Through `WebEnsembles.kept_share_mono` and target 4: where `p * q' ≤ p' * q`, the tree's share does not fall, `reached p q n * whole p' q' n ≤ reached p' q' n * whole p q n`. The stock tree module has monotonicity in depth only; check that this is not there before stating it. Its proof must call `kept_share_mono`.
6. Optional, the first to drop: reaching two given leaves from the root is positively correlated, through `WebEnsembles.ensemble_correlate` on the web with the links pointing the other way. If you drop it, say so.

Tests: the coding at depths 0 to 2 by `decide` if it stays axiom-free; no check at depth 3 (too many courses).

Not asked, and to be said as not proved in the header: a weight for each link on the tree; a floor for other webs that contain a tree; the coding as a permutation of lists.

