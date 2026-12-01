# Row GT: one picture across contexts — a Codex Lean lane

## What we are doing, and why this row

The repository maps 道理 / wisdom formally (read `/Users/ren/theories/AGENTS.md`): proved invariants
that hold across substrates, so people and AI share one checkable ground. One question people
across traditions ask is when several local pictures (contexts, standpoints, judges, tests) can be
joined into one. The core has a relational answer: `NoGlobal` (no context-free reading lies in every
context's support). The operational packages have another: an incompatible pair of effects (no
joint table). Two independent readers found that "where all pairs of tests are compatible no
`NoGlobal` arises" is FALSE as stated: on a classical space with a single state, three fair-coin
claims whose pair tables always report opposite answers give Specker's triangle. `NoGlobal` is a
failure of gluing that classical worlds show; it meets incompatibility only on a seam. This row
proves the seam, the probabilistic notion that real (noisy) data needs, and rankings as a case that
is not physics. Ren said: "Yes, claim it".

## Rules (as in `BRIEF.md` of this folder, which you should read; restated)

- Write ONLY inside `/Users/ren/theories/tmp/simplex-compat-2026-11-30/GT-tables/` and object files
  in `/Users/ren/theories/tmp/simplex-compat-2026-11-30/lib/`. No git, no `.lake`, no other files.
- Compile ONLY with `/Users/ren/theories/tmp/simplex-compat-2026-11-30/leanc.sh` (absolute paths),
  one run at a time, foreground. Never `lake build`, a test suite, a gate or a checker. If it says the
  Mathlib package is missing, stop and report. The machine is shared and loaded.
- If an imported `LayerJoins` module has no object file the wrapper can read, write one with
  `leanc.sh -R L/layer-joins L/layer-joins/LayerJoins/<M>.lean -o …/lib/LayerJoins/<M>.olean`
  (L = `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`).
- Namespace `LayerJoins.GlobalTables` (or `LayerJoins` with clear names). House style (strict scan):
  named, non-private declarations; no `lemma`, `sorry`, `admit`, `axiom`, `opaque`, `native_decide`,
  unnamed `instance`; only Lean's three standard axioms. A doc comment says what is proved and its
  premises, nothing more; no doc-comment line begins with the word "theorem". An unfolding of an
  existing lemma is called "a recognition". No theorem that only conjoins earlier ones. Prefer a
  CALL of an existing theorem to a second proof; sweep before saying something is absent.

## What exists (read before writing)

- `L/becoming/Becoming/Context.lean`: `Local`, `NoGlobal`, `Contextual`. `L/becoming/Becoming/Gluing.lean`
  and `StandpointReports.lean` (the core's Specker triangle `Specker`, `pairwise_possible_without_joint`).
- `L/layer-joins/LayerJoins/ContextJoin.lean`: `classical_not_sure` (for finitely many contexts, a
  decidable support with `NoGlobal`, deterministic readouts on finitely many points and any
  `ObservationalFidelity.FinDist`: the failure masses sum to at least one), `classical_respects_none`.
- `L/becoming/Becoming/JudgingTogether.lean` around line 365: `Option3`, `cycleProfile` (three ballots
  whose pairwise majorities cycle).
- `ObservationalFidelity.FinDist` (finite distributions) — find its file.

Import only modules on main (`Becoming.*`, `ObservationalFidelity.*`, `LayerJoins.ContextJoin`,
Mathlib). Do NOT import `LayerJoins.ClosedCones` or other modules not on main.

## The module: `GT-tables/LayerJoins/GlobalTables.lean`

Setting: claims `C` and values `V` finite with decidable equality; contexts `K` finite;
`within : K → C → Prop` decidable. A context's local readouts are `{c // within k c} → V`;
`restrict k v` is the restriction of a global readout `v : C → V`.

Definitions (choose the cleanest exact form; keep names):
- `ContextTables within`: for each `k`, a table `μ k : ({c // within k c} → V) → ℝ`, nonnegative,
  summing to one.
- `tableSupport μ k v := 0 < μ k (restrict k v)` (a support in the core's sense).
- `HasGlobalTable μ`: `∃ ν : (C → V) → ℝ`, nonnegative, summing to one, whose restriction to every
  context is that context's table (`∀ k t, ∑ v with restrict k v = t, ν v = μ k t`).

Targets:
1. `tableSupport_local`: `Local within (tableSupport μ)` (likely a recognition).
2. `not_hasGlobalTable_of_noGlobal`: `NoGlobal (tableSupport μ) → ¬ HasGlobalTable μ`.
   (A global table puts positive weight on some readout; it lies in every context's support.)
3. The seam, on a finite classical model (points `U` finite, a state `p : U → ℝ` nonnegative summing
   to one, or `FinDist U`): per-claim tests `M : C → V → U → ℝ` with `∑ a, M c a u = 1`, each
   SHARP: `M c a u = 0 ∨ M c a u = 1`; context tables realized at each point,
   `J : (k : K) → ({c // within k c} → V) → U → ℝ`, nonnegative, `∑ t, J k t u = 1`, whose marginal
   on each claim of the context is that claim's test (`∀ k c (hc : within k c) a u,
   ∑ t with t ⟨c, hc⟩ = a, J k t u = M c a u`). Then the tables `μ k t := ∑ u, p u * J k t u` have
   a global table: `hasGlobalTable_of_sharp` (headline). Mathematics: at each point the sharp
   tests pick one readout `φ u : C → V`; marginals force `J k t u` to be the indicator of
   `t = restrict k (φ u)`; push `p` forward along `φ`. Corollary `not_noGlobal_of_sharp`
   (a call of 2's contrapositive direction, or direct).
4. The sharpness premise is needed: `sharp_needed`: one point (`U = Unit`), three Boolean claims, the
   three pair contexts, each test the fair coin (`1/2`), each pair table `1/2` on the two readouts
   whose values differ and `0` on the two where they agree: every premise of 3 holds except
   sharpness, and `NoGlobal (tableSupport μ)`. Reuse the core's Specker scenario (`within`, contexts)
   where it fits; say if it does not.
5. Probabilistic beyond possibilistic: `noisy_triangle`: the same contexts, each pair table `2/5` on
   each disagreeing readout and `1/10` on each agreeing one (disagreement `4/5`): every claim fair in
   every context that holds it, `¬ NoGlobal (tableSupport μ)`, and `¬ HasGlobalTable μ` (any global
   readout of three bits disagrees on at most two of the three pairs, so a global table's three
   disagreement masses sum to at most `2`, while here they sum to `12/5`).
6. Three alternatives (rankings): for `p q r : ℝ` in `[0, 1]` (the rates of A over B, B over C, C over
   A), `rankings_mixture_iff`: there are six nonnegative weights summing to one on the six strict
   orders of three alternatives (`Equiv.Perm (Fin 3)` or an explicit enumeration) that reproduce the
   three rates, exactly where `1 ≤ p + q + r ∧ p + q + r ≤ 2`. The converse is CONSTRUCTIVE: give
   the weights explicitly (`rankings_weights`, with a theorem that they are nonnegative, sum to one
   and reproduce the rates). If the lower bound can be a call of `classical_not_sure` (the cycle
   `A>B, B>C, C>A` as three contexts with `NoGlobal` over strict orders), make it one; if that costs
   more than a direct proof, prove it directly and say so. If it is short, the three ballots of
   `JudgingTogether.cycleProfile` at `p = q = r = 2/3` as a recognition example; and `p = q = r = 9/10`
   as a case where no mixture exists although every single outcome occurs with positive rate.

Fails if: 3 needs a premise beyond those listed; or 6's converse is not constructive.
If any target is false as stated, report the exact true form; do not force it.

End with `#print axioms` for 2, 3, 4, 5, 6. When the file compiles, write its object file:
`leanc.sh -R …/GT-tables …/GT-tables/LayerJoins/GlobalTables.lean -o …/lib/LayerJoins/GlobalTables.olean`.

Report as plain text, no length limit: file path, exact final statements copied from the file, the
last compiler output with `#print axioms`, which targets hold as written, which narrower (exact
form), which existing theorems each statement calls, and anything contradicting this brief.
