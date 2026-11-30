# Row CL2: the design round's verdict

Six designers, six adversarial readers and a verdict on Fable, all reading the Lean only; nothing was built in this round. The full designs, attacks and verdict are in [design-round.json](design-round.json).

## Summary

Verdict for row CL2's design round, from reading the Lean only; nothing was built or run. Four lanes are chosen, on disjoint files, and none changes an existing statement.

- **L1, lossless coarsening of a plain LaxSim (new module):** a unit-stride simulation read in blocks closes at exactly the radii its source closes at. Design A's "settled as never" is retitled, because the coarse object carries only its source's data.
- **L3, the block set as a fine certificate at every stride (MultiScaleViability):** `path_lax_kernel_of_certificate` becomes `Certificate.kernel` of it, and the unit-stride certificate becomes its case.
- **L4, dwell law on path simulations and three obstructions (FamilyLaxViability):** an unaligned minimum dwell leaves the guard for every τ; with wide epochs no unit-stride simulation onto the identity macro absorbs; with narrowed epochs unit stride certifies the same guard at Δ = 1.
- **L2, threshold consequences (StridedLaxComposition), after L1:** per part, and in the closing when ε gaps are at most 1, a coarse block absorb implies the stride-1 absorb; the three-part coarsening certifies 191 at stride 2.

What I checked in the Lean:
- The `LaxSim` and `PathLaxSim` fields, and that `LaxSim.advance_blocks` already gives the relational chain L1's `unit_chain` specialises.
- The whole of `SwitchedDrainWitness`: the attack's narrowed-epoch counterexample to A's boundary holds by hand against `orbit`, `R` and `M`, and the `minDwellLaw` course 40, 39, …, 39 at clock 2τ+1, then 38, holds against `next`.
- `coarsenPath`'s `gain` and `ε` fields for both coarsenings, and `closePathBlockGain`, which the closed corollary rests on.

Not checked: the `det`/`live` shape of `tripleClosedSim`'s macro, `trace_map`'s implicits, and whether `trace_append_iff` is in scope in MultiScaleViability. Each has a named fallback in its lane.

Dropped or deferred: B (moves no number), E (structural, widest cone, collides with L3), D's `unitSim` (the hypotheses of `stride_needed` are trivially satisfiable), and F's relational paths and time-exact letters (no consumer). The question "is a coarser stride needed for one process, epochs and gains free" stays open, narrowed to the certificate and margin routes.

## Lanes and build order

Four lanes, disjoint files.

| Lane | File | Runs |
|---|---|---|
| L1-coarsen | new `Becoming/LaxCoarsening.lean`, plus one import line in `Becoming.lean` | in parallel |
| L3-certificate | `MultiScaleViability.lean` | in parallel |
| L4-family | `FamilyLaxViability.lean` | in parallel |
| L2-strided | `StridedLaxComposition.lean` | after L1 |

- **Parallel lanes:** L1, L3 and L4 each use their own overlay under tmp/. Each is one compile-only scratch build of its module against unmodified main. L3 changes no statement, so L1 and L4 are unaffected by it.
- **L2:** imports L1's module and calls `iterMap_absorb_iff`, `iterMap_absorb_slack`, `LaxSim.coarsen`, `coarsen_certifiesAt_iff` and `unitCertifiesAt_of_closing`. It may start against the frozen signatures and compiles once L1 is green.
- **Within L2:** (a) the instance, (b) the per-part laws, (c) the closed corollary, (d) the block chain. Each is independent of the later ones, and (d) may be left out with a report.
- **Merge order for the train:** L3 first (widest cone, bodies only), then L1, L4, L2. Then one core run, `proof_uses.py`, the render and the gate, once.
- **Machine rule for implementers:** check `uptime`, `memory_pressure` and that `Mathlib.olean` is present before any `lake` call. Use `lake +leanprover/lean4:v4.30.0-rc2`, never in a linked worktree. At most 3 builds queued. No full suite per lane.
- **Reviewers** read the code and the lane's build log; they do not run tests.

## L1-coarsen: A (retitled): lossless coarsening of a plain LaxSim at a fixed radius; with F's threshold law said once

Modules: LaxCoarsening.lean (NEW; imports Becoming.MultiScaleViability only; namespace Becoming; universes u v w z as in MultiScaleViability), /Users/ren/theories/.claude/worktrees/full-review-20261129/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming.lean (one import line, added by this lane)

### Frozen statements

```lean
All term-mode or small tactic, Init-only, no simp/omega, Naturals.* where core lemmas carry propext.

-- 1. Threshold law (said once; L2 calls it)
theorem iterMap_absorb_iff {g : Nat → Nat} (mono : ∀ {a b : Nat}, a ≤ b → g a ≤ g b) (n Δ : Nat) :
    Viability.iterMap g (n + 1) Δ ≤ Δ ↔ g Δ ≤ Δ
  -- mpr must be a call of Viability.natOrderedScale.iterMap_le_of_absorb
theorem iterMap_absorb_slack {g : Nat → Nat} (mono : ∀ {a b : Nat}, a ≤ b → g a ≤ g b) (n Δ c : Nat)
    (hc : c ≤ 1) : Viability.iterMap g (n + 1) Δ + c ≤ Δ → g Δ + c ≤ Δ
theorem iterMap_absorb_slack_of_step {g : Nat → Nat} (mono : ∀ {a b : Nat}, a ≤ b → g a ≤ g b) (n Δ c : Nat) :
    g Δ + c ≤ Δ → Viability.iterMap g (n + 1) Δ + c ≤ Δ
def dropStep (r : Nat) : Nat := cond (Nat.ble 10 r) 9 0
theorem dropStep_mono : ∀ {a b : Nat}, a ≤ b → dropStep a ≤ dropStep b
theorem slack_two_contrast : Viability.iterMap dropStep 2 10 + 2 ≤ 10 ∧ ¬ (dropStep 10 + 2 ≤ 10)   -- by decide

-- 2. Peak of the first n+1 iterates
def peakIter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, r => r
  | n + 1, r => CoreHelpers.natMax r (peakIter f n (f r))
theorem le_peakIter (f : Nat → Nat) : ∀ n r, r ≤ peakIter f n r
theorem peakIter_mono {f : Nat → Nat} (mono : ∀ {a b}, a ≤ b → f a ≤ f b) : ∀ n {r₁ r₂}, r₁ ≤ r₂ → peakIter f n r₁ ≤ peakIter f n r₂
theorem iterMap_le_peakIter (f : Nat → Nat) : ∀ n i r, i ≤ n → Viability.iterMap f i r ≤ peakIter f n r
theorem peakIter_le_of_absorb {f : Nat → Nat} (mono : ∀ {a b}, a ≤ b → f a ≤ f b) {Δ : Nat} (absorb : f Δ ≤ Δ) : ∀ n {r}, r ≤ Δ → peakIter f n r ≤ Δ

-- 3. Closing predicates (binders {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {P : Process S A} {R : Process Q B} {π : S → Q} {M : SlackDist Q} throughout; σ where shown)
def LaxSim.unitTight (sim : LaxSim P R π id M) : LaxSim P R π id M
  -- sim's fields except β := id, η := 0; excursion: w₁.length < 1 forces w₁ = []
def LaxSim.UnitCertifiesAt (sim : LaxSim P R π id M) (G : S → Prop) (s₀ : S) (Δ : Nat) : Prop :=
  ∃ guardQ K : Q → Prop, Viability.Certificate R guardQ K ∧ K (π s₀) ∧ sim.α Δ + sim.ε ≤ Δ ∧
    (∀ q u, guardQ q → M.d (π u) q ≤ Δ → G u) ∧ sim.Epoch 0 s₀
theorem LaxSim.UnitCertifiesAt.kernel {sim : LaxSim P R π id M} {G : S → Prop} {s₀ : S} {Δ : Nat}
    (h : sim.UnitCertifiesAt G s₀ Δ) : Viability.Kernel P G s₀      -- one call of lax_kernel_of_certificate at sim.unitTight
theorem LaxSim.unitCertifiesAt_of_closing (sim : LaxSim P R π id M) {guardQ K : Q → Prop} {G : S → Prop}
    (cert : Viability.Certificate R guardQ K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β Δ + sim.η → G u) {s₀ : S}
    (epoch₀ : sim.Epoch 0 s₀) (init : K (π s₀)) : sim.UnitCertifiesAt G s₀ Δ      -- via β_ge_id
def PathLaxSim.CertifiesAt {σ : Nat → Nat} (sim : PathLaxSim P R π σ M) (G : S → Prop) (s₀ : S) (Δ : Nat) : Prop :=
  ∃ guardQ K : Q → Prop, Viability.Certificate R guardQ K ∧ K (π s₀) ∧ sim.α Δ + sim.ε ≤ Δ ∧
    (∀ q i u, guardQ q → (∃ k, i < σ (k + 1) - σ k) → M.d (π u) (sim.mid q i) ≤ sim.β Δ + sim.η → G u) ∧
    sim.Epoch (σ 0) s₀ ∧ sim.EpochQ 0 (π s₀)
theorem PathLaxSim.CertifiesAt.kernel {σ} {sim : PathLaxSim P R π σ M} {G} {s₀} {Δ}
    (h : sim.CertifiesAt G s₀ Δ) : Viability.Kernel P G s₀      -- one call of path_lax_kernel_of_certificate

-- 4. The chain and the coarsening
theorem LaxSim.unit_chain (sim : LaxSim P R π id M) (stepQ : Q → Q) (det : ∀ q b q', R.step q b q' → q' = stepQ q) :
    ∀ {t : Nat} {s s' : S} {q : Q} {r : Nat} {w : List A},
      sim.Epoch t s → sim.EpochQ t q → M.d (π s) q ≤ r → Trace P s w s' →
      sim.EpochQ (t + w.length) (Viability.iterMap stepQ w.length q) ∧
        M.d (π s') (Viability.iterMap stepQ w.length q) ≤ Viability.iterMap (fun x => sim.α x + sim.ε) w.length r
def LaxSim.coarsen (sim : LaxSim P R π id M) (stepQ : Q → Q) (det : ∀ q b q', R.step q b q' → q' = stepQ q) (n : Nat) :
    PathLaxSim P (detProcess (Viability.iterMap stepQ (n + 1))) π (fun k => (n + 1) * k) M
  -- Epoch := sim.Epoch; EpochQ k q := sim.EpochQ ((n + 1) * k) q; α r := sim.α (iterMap (fun x => sim.α x + sim.ε) n r);
  -- ε := sim.ε; β := peakIter (fun x => sim.α x + sim.ε) n; η := 0; mid q i := iterMap stepQ i q

-- 5. Lossless coarsening at a fixed radius (NOT to be titled 'a coarser stride is never needed')
theorem LaxSim.coarsen_certifiesAt_unit (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) (n : Nat) {G : S → Prop} {s₀ : S} {Δ : Nat}
    (h : (sim.coarsen stepQ det n).CertifiesAt G s₀ Δ) : sim.UnitCertifiesAt G s₀ Δ
  -- witness: the block orbit  K₁ q' := ∃ q i, K q ∧ i ≤ n ∧ q' = iterMap stepQ i q ; absorb via iterMap_absorb_iff.mp
theorem LaxSim.coarsen_closes (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) (n : Nat) {guardQ K : Q → Prop} {G : S → Prop}
    (cert : Viability.Certificate R guardQ K) (liveK : ∀ q, K q → ∃ b, R.step q b (stepQ q))
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ) (margin : ∀ q u, guardQ q → M.d (π u) q ≤ Δ → G u)
    {s₀ : S} (epoch₀ : sim.Epoch 0 s₀) (init : K (π s₀)) : (sim.coarsen stepQ det n).CertifiesAt G s₀ Δ
  -- keeps K (guardQ := K, K := K); path margin through peakIter_le_of_absorb
theorem LaxSim.coarsen_certifiesAt_iff (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) (live : ∀ q, ∃ b, R.step q b (stepQ q)) (n : Nat)
    {G : S → Prop} {s₀ : S} {Δ : Nat} :
    (sim.coarsen stepQ det n).CertifiesAt G s₀ Δ ↔ sim.UnitCertifiesAt G s₀ Δ

Not built from design A: coarsen_fine_certificate (vacuous by kernel_iff_certificate; the explicit set is L3's blockSet of the coarsening), three_part_coarsened_lax_kernel (duplicate of three_part_stride_one_seven), absorb_of_iterMap_absorb under that name (it is iterMap_absorb_iff.mp).
```

### Falsifier

- **Axioms:** any declaration here shows a non-empty axiom report (watch `Nat.lt_or_ge`, `Nat.decLe`, `Nat.lt_or_eq_of_le`). Fallback: a `Nat.ble` case split.
- **Coarsen fields:** `coarsen`'s `sim_block` or `excursion` does not close with `(n+1)*(k+1) ≡ (n+1)*k + (n+1)` and `iterMap_succ_apply`.
- **The radius does not survive:** `coarsen_certifiesAt_unit` needs a radius other than Δ or a premise beyond `det`. Then "same radius" is false and the lane reports one direction only.
- **Vacuity:** if L2's three-part instance does not check at Δ = 7, the iff has no evaluated instance and must be reported as such.
- **Wording:** the records must say "a coarsening closes at Δ exactly when its source does". The sentence "a coarser stride is never needed" is refuted by L4's wide-epoch theorem and by `stride_needed`.

### Notes for the implementer

**What we are doing:** proving that reading a unit-stride lax simulation in blocks of n+1 loses no radius. The block orbit of the certificate is the stride-1 certificate, and the tight in-block bound `peakIter` equals Δ under absorption. Row CL's 191-versus-190 comparison then becomes a case in L2.

- **Chain:** `LaxSim.advance_blocks` (MultiScaleViability.lean, around line 248) is the relational form of `unit_chain`. A direct Trace induction mirroring `SubstrateLaxSim.held_chain` (StridedLaxComposition.lean:506) is acceptable; name `advance_blocks` in the docstring.
- **Reductions used:** `iterMap` is tail-recursive (`iterMap g (n+1) x ≡ iterMap g n (g x)`), and `Viability.iterMap_succ_apply` gives the head form. `detProcess` is at Frame.lean:392 with step `t = step s`.
- **`live`:** only the iff takes the global premise. `coarsen_closes` takes liveness on K.
- **If the board refuses a new module:** put the same declarations, unchanged, at the top of StridedLaxComposition.lean in `namespace Becoming`, and merge L1 into L2.
- **Checks:** claim on the board before a scratch build. Compile-only, one module, overlay under tmp/, `lake +leanprover/lean4:v4.30.0-rc2`, never in a linked worktree. No full suite; report which checks ran. Commits carry no Co-Authored-By trailer.

## L3-certificate: C (certificate part): the block set is a fine certificate at every stride; the path kernel transfer and the unit-stride certificate become its cases

Modules: MultiScaleViability.lean

### Frozen statements

```lean
New section after `LaxSim.toPath` and before `path_lax_kernel_of_certificate`. Binders throughout: {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}.

def PathLaxSim.certifiedSet (sim : PathLaxSim P R π σ M) (K : Q → Prop) (Δ : Nat) : S → Prop :=
  fun s => ∃ k q, sim.Epoch (σ k) s ∧ sim.EpochQ k q ∧ K q ∧ M.d (π s) q ≤ Δ
def PathLaxSim.blockSet (sim : PathLaxSim P R π σ M) (K : Q → Prop) (Δ : Nat) : S → Prop :=
  fun s => ∃ k q s₀ (w : List A), sim.Epoch (σ k) s₀ ∧ sim.EpochQ k q ∧ K q ∧ M.d (π s₀) q ≤ Δ ∧
    w.length < σ (k + 1) - σ k ∧ Trace P s₀ w s
theorem PathLaxSim.certifiedSet_sub_blockSet (sim : PathLaxSim P R π σ M) {K : Q → Prop} {Δ : Nat} :
    ∀ s, sim.certifiedSet K Δ s → sim.blockSet K Δ s
theorem PathLaxSim.blockSet_unit (sim : PathLaxSim P R π σ M) (unit : ∀ k, σ (k + 1) = σ k + 1) {K : Q → Prop} {Δ : Nat} :
    ∀ s, sim.blockSet K Δ s → sim.certifiedSet K Δ s
theorem PathLaxSim.certifiedSet_start (sim : PathLaxSim P R π σ M) {K : Q → Prop} (Δ : Nat) {s₀ : S}
    (epoch₀ : sim.Epoch (σ 0) s₀) (epochQ₀ : sim.EpochQ 0 (π s₀)) (init : K (π s₀)) : sim.certifiedSet K Δ s₀
theorem PathLaxSim.blockSet_least (sim : PathLaxSim P R π σ M) {K : Q → Prop} {Δ : Nat} {C : S → Prop}
    (closed : Invariant P C) (contains : ∀ s, sim.certifiedSet K Δ s → C s) : ∀ s, sim.blockSet K Δ s → C s
theorem PathLaxSim.blockSet_invariant (sim : PathLaxSim P R π σ M) {K : Q → Prop} (closedK : Invariant R K)
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ) : Invariant P (sim.blockSet K Δ)
theorem PathLaxSim.blockSet_certificate (sim : PathLaxSim P R π σ M) {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q i u, guardQ q → (∃ k, i < σ (k + 1) - σ k) → M.d (π u) (sim.mid q i) ≤ sim.β Δ + sim.η → guardS u) :
    Viability.Certificate P guardS (sim.blockSet K Δ)
theorem PathLaxSim.certifiedSet_within (sim : PathLaxSim P R π σ M) {guardQ K : Q → Prop} {guardS : S → Prop}
    (within : ∀ q, K q → guardQ q) (Δ : Nat)
    (margin : ∀ q u, guardQ q → M.d (π u) (sim.mid q 0) ≤ sim.β Δ + sim.η → guardS u) :
    ∀ s, sim.certifiedSet K Δ s → guardS s
theorem PathLaxSim.certifiedSet_invariant (sim : PathLaxSim P R π σ M) (unit : ∀ k, σ (k + 1) = σ k + 1)
    {K : Q → Prop} (closedK : Invariant R K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ) : Invariant P (sim.certifiedSet K Δ)
  -- must be blockSet_unit ∘ blockSet_invariant ∘ certifiedSet_sub_blockSet
theorem PathLaxSim.unit_stride_certificate (sim : PathLaxSim P R π σ M) (unit : ∀ k, σ (k + 1) = σ k + 1)
    {guardQ K : Q → Prop} {guardS : S → Prop} (cert : Viability.Certificate R guardQ K) (Δ : Nat)
    (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) (sim.mid q 0) ≤ sim.β Δ + sim.η → guardS u) :
    Viability.Certificate P guardS (sim.certifiedSet K Δ)
theorem LaxSim.certifiedSet_toPath (sim : LaxSim P R π σ M) (K : Q → Prop) (Δ : Nat) :
    sim.toPath.certifiedSet K Δ = sim.certifiedSet K Δ := rfl

OLD THEOREMS THAT MUST BECOME CALLS (statements byte-identical, bodies only):
- path_lax_kernel_of_certificate := (PathLaxSim.blockSet_certificate sim cert Δ absorb margin).kernel (PathLaxSim.certifiedSet_sub_blockSet sim s₀ (PathLaxSim.certifiedSet_start sim Δ epoch₀ epochQ₀ init))   -- no blockTraceBound; update its docstring
- LaxSim.certifiedSet_start := PathLaxSim.certifiedSet_start sim.toPath Δ epoch₀ (sim.epoch_proj 0 s₀ epoch₀) init
- LaxSim.certifiedSet_invariant := PathLaxSim.certifiedSet_invariant sim.toPath unit closedK Δ absorb
- LaxSim.unit_stride_certificate := PathLaxSim.unit_stride_certificate sim.toPath unit cert Δ absorb margin   (no β_ge_id in `within`)
These three sit in the later 'Unit stride' section; keep them there, after the new section.

NOT built: any move of length_snoc/trace_snoc out of CausalAbstraction; SwitchedDrainWitness.certifiedSet_not_invariant; blockSets_not_pooled; block_certificate; path comp; path hide/SealTree.
```

### Falsifier

- **Fields do not chain:** `blockSet_invariant` does not go through from the `PathLaxSim` fields plus `closedK` and `absorb` alone. Then the path structure's fields do not chain block to block the way `blockTraceBound` uses them, and the join is not made. Keep the old body and report.
- **Defeq at `toPath`:** the three `LaxSim` bodies at `toPath` fail to elaborate (`certifiedSet_toPath` not `rfl`, or `sim.toPath.mid q 0` not reducing to `q`). Keep those old bodies and report the duplication.
- **Axioms:** a non-empty axiom report on `path_lax_kernel_of_certificate` after the change.
- **Wording:** the telling must not say "the block-start set is invariant only at unit stride". A constant-epoch self-loop at stride 2 refutes it. Correct form: "always invariant at unit stride; need not be at stride 2 or more whenever the epoch pins a clock".

### Notes for the implementer

**What we are doing:** naming, at every stride, the explicit least fine invariant set behind every lax closing. That is the block starts' in-block hull. One certificate theorem then carries the kernel transfer, and the unit-stride certificate is its case, so two invariance proofs become one.

- **Snoc steps:** use `trace_append_iff.mpr ⟨_, tr, .cons step (.nil _)⟩` and `ListTests.length_append w [a]` if both are in scope here. The attack reads them as available through Frame and Prelude; I did not verify the import. Otherwise add two private local lemmas. Do not touch CausalAbstraction.
- **End of block in `blockSet_invariant`:**
  - split on `Nat.lt_or_eq_of_le` (check its axioms; fall back to a local split lemma);
  - epoch at σ(k+1) from `Viability.epochTrace` (Viability.lean:572), transported along `add_sub_of_le (Nat.le_of_lt (sim.strict k))` with an explicit motive;
  - new block start with word `[]` and `Naturals.le_sub_of_add_le (sim.strict (k+1))`.
- **Unit stride:** `blockSet_unit` needs a private `nil_of_lt_one`.
- **Cone:** this file sits under the whole composition stack. Statements are unchanged, so only recompilation follows. Scratch-build this module compile-only in an overlay. The cone build belongs to the train's single core run, followed by `proof_uses.py` and the render.
- **Telling:** call `blockSet` "reached inside a block from a certified block start", not a tube. Name the downstream closings only as unchanged callers. The KERNEL.md §2.3 sentence changes through the batch, never by hand.

## L4-family: D (corrected) with A's boundary: the dwell law on path simulations; alignment, not duration; when a coarser stride is needed for one process (epoch domain)

Modules: FamilyLaxViability.lean

### Frozen statements

```lean
Section Dwell variables as in the file ({ι : Type x} {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {P : ι → Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}).

-- 1. Pullback of a kernel along a step map (fresh universes for T; docstring cites Reach.map, Frame.lean:228)
theorem Viability.kernel_of_stepMap {T : Type y} {S : Type u} {A : Type v} {L : Process T A} {P : Process S A}
    (f : T → S) (map : ∀ x a x', L.step x a x' → P.step (f x) a (f x')) {guard : S → Prop} {x : T}
    (kept : Viability.Kernel P guard (f x)) : Viability.Kernel L (fun y => guard (f y)) x

-- 2. Dwell law for path simulations
def PathLaxSim.CommonEpochs (sim : ∀ p, PathLaxSim (P p) R π σ M) : Prop :=
  (∀ p p' t s, (sim p).Epoch t s → (sim p').Epoch t s) ∧ (∀ p p' k q, (sim p).EpochQ k q → (sim p').EpochQ k q)
def PathLaxSim.dwellSim (sim : ∀ p, PathLaxSim (P p) R π σ M) (common : PathLaxSim.CommonEpochs sim) (m₀ : ι)
    (α β : Nat → Nat) (α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂) (β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂) (ε η : Nat)
    (hα : ∀ p r, (sim p).α r ≤ α r) (hβ : ∀ p r, (sim p).β r ≤ β r) (hε : ∀ p, (sim p).ε ≤ ε) (hη : ∀ p, (sim p).η ≤ η)
    (mid : Q → Nat → Q) (hmid : ∀ p q i, (sim p).mid q i = mid q i) :
    PathLaxSim (dwellLaw P σ) R (fun x => π x.1) σ M
  -- Epoch t x := x.2.1 = t ∧ (sim x.2.2).Epoch t x.1 ; EpochQ k q := (sim m₀).EpochQ k q ; mid := mid
theorem PathLaxSim.dwell_lax_kernel (sim : ∀ p, PathLaxSim (P p) R π σ M) (common : PathLaxSim.CommonEpochs sim) (m₀ : ι)
    (α β : Nat → Nat) (α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂) (β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂) (ε η : Nat)
    (hα : ∀ p r, (sim p).α r ≤ α r) (hβ : ∀ p r, (sim p).β r ≤ β r) (hε : ∀ p, (sim p).ε ≤ ε) (hη : ∀ p, (sim p).η ≤ η)
    (mid : Q → Nat → Q) (hmid : ∀ p q i, (sim p).mid q i = mid q i)
    {guardQ K : Q → Prop} {guardS : S → Prop} (cert : Viability.Certificate R guardQ K) (Δ : Nat) (absorb : α Δ + ε ≤ Δ)
    (margin : ∀ q i u, guardQ q → (∃ k, i < σ (k + 1) - σ k) → M.d (π u) (mid q i) ≤ β Δ + η → guardS u)
    {s₀ : S} (m : ι) (epoch₀ : (sim m).Epoch (σ 0) s₀) (epochQ₀ : (sim m).EpochQ 0 (π s₀)) (init : K (π s₀)) :
    Viability.Kernel (dwellLaw P σ) (fun x => guardS x.1) (s₀, σ 0, m)
  -- one call of path_lax_kernel_of_certificate
OLD, MUST BECOME A CALL: LaxSim.dwellSim (statement byte-identical): its sim_block and excursion fields become projections of PathLaxSim.dwellSim (fun p => (sim p).toPath) common m₀ α β α_mono β_mono ε η hα hβ hε hη (fun q _ => q) (fun _ _ _ => rfl). LaxSim.dwell_lax_kernel keeps statement and body.

-- 3. A member held in the dwell law (so member kernels are honestly cases)
theorem dwell_of_member_trace (P : ι → Process S A) (σ : Nat → Nat) (m : ι) :
    ∀ {s t : S} {w : List A} (n : Nat), Trace (P m) s w t → Trace (dwellLaw P σ) (s, n, m) w (t, n + w.length, m)
theorem kernel_of_dwell (P : ι → Process S A) (σ : Nat → Nat) {g : S → Prop} {s : S} {n : Nat} {m : ι}
    (kept : Viability.Kernel (dwellLaw P σ) (fun x => g x.1) (s, n, m)) : Viability.Kernel (P m) g s

-- 4. Coarser prescribed schedule (docstring: the KERNEL at the same state moves; no certificate improves)
theorem dwellLaw_step_of_starts {σ σ' : Nat → Nat} (starts : ∀ j, ∃ k, σ' j = σ k) :
    ∀ x a x', (dwellLaw P σ').step x a x' → (dwellLaw P σ).step x a x'
theorem dwell_kernel_of_starts {σ σ' : Nat → Nat} (starts : ∀ j, ∃ k, σ' j = σ k) {guard : S × Nat × ι → Prop}
    {x : S × Nat × ι} (kept : Viability.Kernel (dwellLaw P σ) guard x) : Viability.Kernel (dwellLaw P σ') guard x
  -- call of kernel_of_stepMap at the identity

-- 5. Minimum dwell without alignment
def minDwellLaw (P : ι → Process S A) (τ : Nat) : Process (S × Nat × ι) A :=
  ⟨fun x a x' => (P x.2.2).step x.1 a x'.1 ∧ ((x'.2.1 = x.2.1 + 1 ∧ x'.2.2 = x.2.2) ∨ (τ ≤ x.2.1 + 1 ∧ x'.2.1 = 0))⟩
-- in namespace SwitchedDrainWitness:
theorem hold_true (τ : Nat) : ∀ j, Reach (minDwellLaw P τ) (s₀, 0, true) ((40, 2 * j), 2 * j, true)
theorem min_dwell_leaves (τ : Nat) :
    Reach (minDwellLaw P τ) (s₀, 0, true) ((38, 2 * τ + 1 + 1), 1, false) ∧ ¬ guardS (38, 2 * τ + 1 + 1)
theorem aligned_not_duration :
    (∀ m, Viability.Kernel (dwellLaw P σ₂) (fun x => guardS x.1) (s₀, σ₂ 0, m)) ∧
    ∀ τ, ¬ Viability.Kernel (minDwellLaw P τ) (fun x => guardS x.1) (s₀, 0, true)
theorem dwell_unit_leaves : Reach (dwellLaw P id) (s₀, 0, true) ((38, 2), 2, false) ∧ ¬ guardS (38, 2)

-- 6. One process, identity macro held: neededness is relative to the epoch domain (from A, corrected)
theorem unit_absorb_forced (sim' : LaxSim (P true) R π₀ id M) {k x r : Nat} (even : odd k = false)
    (ep : sim'.Epoch k (x + 1, k)) (epQ : sim'.EpochQ k (x + 1 + r)) : r + 1 ≤ sim'.α r + sim'.ε
theorem unit_wide_epochs_never_absorb (sim₁ : LaxSim (P true) R π₀ id M)
    (epoch : sim₁.Epoch 0 (1, 0)) (epochQ : ∀ q, sim₁.EpochQ 0 q) (Δ : Nat) : ¬ sim₁.α Δ + sim₁.ε ≤ Δ
  -- unit_absorb_forced at k = 0, x = 0, r = Δ
def narrowSim : LaxSim (P true) R π₀ id M
  -- Epoch t s := s = (orbit true t, t); EpochQ _ q := 39 ≤ q ∧ q ≤ 40; α _ := 1; β := id; ε := 0; η := 0
theorem narrow_unit_certifies : LaxSim.Certifies (fun _ : Unit => narrowSim) guardS s₀
  -- guardQ, K = {40}, kcert, Δ = 1, margin = floor

NOT built: unitSim, unit_not_certifies, unit_absorb_fails; LaxSim.unit_stride_switching_kernel (a docstring reading of kernel_of_stepMap with unit_stride_pooled_kernel); closed_path_dwell_lax_kernel; the claim that three_part_stride_two_lax_kernel is a one-member case.
```

### Falsifier

- **`min_dwell_leaves`:** the switch at count 2τ (`τ ≤ 2τ + 1`) is not admitted by `minDwellLaw`, or `next false (39, 2τ+1) ()` is not `(38, 2τ+2)`. Hand-checked against `next`/`push`: member true goes down at even clocks and member false down at odd ones.
- **`narrow_unit_certifies`:** if `sim_block` cannot be met with `α ≡ 1`, the counter-contrast falls and the wide-epoch theorem would read as a real neededness result. That would have to be reported, not hidden. Hand-checked: `q − orbit true (k+1) ≤ 40 − 39`.
- **Delegation:** if `LaxSim.dwellSim`'s field delegation fails by defeq at `toPath`, the "written once" claim is withdrawn and the duplication reported.
- **`hmid`:** no coupled family is exhibited that meets the common-path premise, so the lift's coupled reading stays a recognition. The record must say the path dwell law is proved, not that a coupled family at stride 2 or more is.
- **Scope of "alignment, not duration":** shown on this family for every τ, not in general.

### Notes for the implementer

**What we are doing:** lifting the dwell law to the structure every closing at stride 2 or more produces, and settling two sharp points on `SwitchedDrainWitness`.
- Duration without alignment never suffices, for any τ. This corrects VERDICT-1's "dwell ≥ stride" wording.
- For one process with the identity macro, reading and drop metric held, a coarser stride is needed exactly relative to the epoch domain: wide epochs never absorb at unit stride, while orbit-narrowed epochs certify the same guard at Δ = 1.

Proof pointers:
- **`kernel_of_stepMap`:** `fun t ⟨w, tr⟩ => kept (f t) ⟨w, trace_map map tr⟩` with `Generative.trace_map`. If its implicits or universes fight, use a 6-line induction on the trace.
- **`PathLaxSim.dwellSim`:** copy the `sim_block` and `excursion` bodies of `LaxSim.dwellSim` (lines 293–306), then transport along `hmid x.2.2 q w₁.length` with an explicit motive.
- **`unit_absorb_forced`:** `sim'.sim_block k (x+1, k) (x+1+r) r [()] (x, k+1) ep epQ`.
  - distance by `Naturals.add_sub_cancel_left`;
  - length by `(succ_sub_self k).symm`;
  - step by `⟨trivial, (next_even true (x+1) even).symm⟩` up to orientation;
  - `R`'s step forces `q' = x+1+r`.
- **`narrowSim`:**
  - `epoch_step` is `orbitSim`'s;
  - `epoch_proj` needs 39 ≤ orbit true k ≤ 40, by cases on `odd k`;
  - `sim_block` uses `single_of_length`, `trace_end` and `orbit_next`;
  - one small lemma: `q ≤ 40 → 39 ≤ o → q − o ≤ 1`.
- **Arithmetic:** `Nat.mul_succ`, `Nat.two_mul`; no `simp` or `omega`; `Naturals.*` in place of core lemmas that carry `propext`.
- **Checks:** only the root imports this module. One compile-only scratch build in an overlay with `lake +leanprover/lean4:v4.30.0-rc2`; no full suite. Edit the docstring of `stride_needed` and the module docstring so they say "relative to the epoch domain".

## L2-strided: F (corrected) with A's instance: coarsening never changes which radii absorb, per part and in the closing when ε gaps are at most 1; the three-part coarsening certifies 191; the relational clock-exact block chain

Modules: StridedLaxComposition.lean (adds `import Becoming.LaxCoarsening`)

### Frozen statements

```lean
Build in this priority order; each step is independent of the later ones.

-- (a) The three-part comparison as a case (namespace StrideTwoWitness)
def tripleStep (q : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)]) :
    Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)] :=
  (subStep240 (fun _ => q.1) (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] q.2) (),
   (partPath q.1 q.2.1, (partPath q.1 q.2.2.1, partPath q.1 q.2.2.2)))
theorem tripleStep_det : ∀ q b q', (closedMacroProcess RX240 (listPortProcess (fun _ => partMacro) (4, true) [(10, false), (10, false)])
    (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)])).step q b q' → q' = tripleStep q
theorem tripleStep_live : ∀ q, ∃ b, (closedMacroProcess RX240 (listPortProcess (fun _ => partMacro) (4, true) [(10, false), (10, false)])
    (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)])).step q b (tripleStep q)
theorem three_part_coarsened_certifies_191 :
    (tripleClosedSim.coarsen tripleStep tripleStep_det 1).CertifiesAt (fun u => ∀ k, 191 ≤ u.1 k)
      (fun _ => 198, OpenComposition.composeListInit (fun _ => (99, false)) (4, true) [(10, false), (10, false)]) 7
  -- MUST be a call: (LaxSim.coarsen_certifiesAt_iff tripleClosedSim tripleStep tripleStep_det tripleStep_live 1).mpr
  --   (LaxSim.unitCertifiesAt_of_closing tripleClosedSim tripleCert 7 … triple_absorb_seven-through-composeList_closed_absorb … triple_margin_seven … epoch₀ rfl)
  -- docstring: 'stride 2 does not force 190', not 'the cause of 190'

-- (b) Per-part: a coarsened part absorbs exactly where its source does (calls of L1's iterMap_absorb_iff / iterMap_absorb_slack)
theorem SubstrateLaxSim.coarsenPath_absorb_iff {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat}
    {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (epochQX_free : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (epochQ_step : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h)) (n Δ rH : Nat) :
    (simX.coarsenPath stepQ det epochQX_free epochQ_step n).gain Δ rH + (simX.coarsenPath stepQ det epochQX_free epochQ_step n).ε ≤ Δ ↔
      simX.gain Δ rH + simX.ε ≤ Δ
theorem SubstrateLaxSim.coarsenPath_absorb_slack (same binders) (c : Nat) (hc : c ≤ 1) :
    (simX.coarsenPath stepQ det epochQX_free epochQ_step n).gain Δ rH + simX.ε + c ≤ Δ → simX.gain Δ rH + simX.ε + c ≤ Δ
theorem OpenSubLaxSim.coarsenPath_absorb_iff / OpenSubLaxSim.coarsenPath_absorb_slack : the same two statements for
    (simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX) with the binders of OpenSubLaxSim.coarsenPath (line 685), at (n Δ rX : Nat), gain Δ rX.

-- (c) The closing: with ε gaps ≤ 1 the coarse block absorb implies the stride-1 absorb
theorem coarsened_closed_absorb_unit {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX) (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n δ Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε simC.ε ≤ simX.ε + 1) (gapC : CoreHelpers.natMax simX.ε simC.ε ≤ simC.ε + 1)
    (absorb : closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ (n + 1) Δ + CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    CoreHelpers.natMax (simX.gain Δ (simC.drawMod Δ)) (simC.gain Δ Δ) + CoreHelpers.natMax simX.ε simC.ε ≤ Δ
  -- docstring pairs it with L1's slack_two_contrast: the bookkeeping lever needs an ε gap ≥ 2

-- (d) Relational, clock-exact block step; held_chain becomes its case
def heldDraw {QX Ext BX : Type} (RX : Process QX ((Ext → Nat) × BX)) (hQ : Ext → Nat) : Process QX BX where
  step q b q' := RX.step q (hQ, b) q'
def heldRel {QX Ext BX : Type} (RX : Process QX ((Ext → Nat) × BX)) (L : Nat) : Process QX ((Ext → Nat) × Unit) where
  step q a q' := ∃ bs : List BX, bs.length = L ∧ Trace (heldDraw RX a.1) q bs q'
theorem heldDraw_trace_det {QX Ext BX : Type} {RX : Process QX ((Ext → Nat) × BX)} (stepQ : QX → (Ext → Nat) → QX)
    (det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h) (hQ : Ext → Nat) :
    ∀ {q q' : QX} {bs : List BX}, Trace (heldDraw RX hQ) q bs q' → q' = Viability.iterMap (fun y => stepQ y hQ) bs.length q
theorem SubstrateLaxSim.block_chain {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat}
    {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (hQ : Ext → Nat) (rH : Nat) :
    ∀ {t : Nat} {x x' : Ext → Nat} {w : List ((Ext → Nat) × Env)} {qX : QX} {rX : Nat},
      simX.EpochX t x → simX.EpochQX t qX → MX.d (πX x) qX ≤ rX →
      (∀ a, a ∈ w → ∀ j, distNat (a.1 j) (hQ j) ≤ rH) →
      Trace (SubstratePortProcess G envDraw jointAdm) x w x' →
      ∃ qX', (heldRel RX w.length).step qX (hQ, ()) qX' ∧ simX.EpochQX (t + w.length) qX' ∧
        MX.d (πX x') qX' ≤ Viability.iterMap (fun r => simX.gain r rH + simX.ε) w.length rX
OLD, MUST BECOME A CALL: SubstrateLaxSim.held_chain (statement byte-identical) := block_chain + heldDraw_trace_det + epochQX_free.

NOT built: relational path structures (Mid), time-exact letters, `hold`, `pick`, a sampled-epoch coarsening, OpenSubLaxSim.held_chain's refactor, a two-channel coupled dwell instance.
```

### Falsifier

- **(a) the instance:** the macro of `tripleClosedSim` is not functional or not live in the assumed shape (`listPortProcess` labels, `partMacro` step = `partPath a.1 q`), or the closing does not check at Δ = 7. Then the reading "stride 2 does not force 190" has no theorem behind it. Drop (a), report it, and say L1's iff has no evaluated instance.
- **(c) the closed corollary:** it fails to elaborate because the coarsened parts' `EpochX`/`EpochQX` do not unify, or `closePathBlockGain`'s unfolded form does not match the hand derivation. Report it; do not weaken silently. A true counter-instance (monotone gains, ε gaps ≤ 1, coarse absorbs, stride 1 does not) would refute the hand argument and reopen the bookkeeping route.
- **(d) the block chain:** `block_chain` needs `det` or a time-free epoch. Then the claim "the block step needs neither" is false.
- **Wording:** (b) and (c) are about absorption only. They do not say a coarser stride is never needed: the certificate's reachable set and the path-measured margin remain routes.
- **`heldRel`:** the docstring must say "every heldRel step is a heldMacro step under det" (inclusion). The empty `RX` refutes equality.

### Notes for the implementer

**What we are doing:** turning L1's general law into the row's cases and into a sharp obstruction for the closing. In systems whose parts' own ε is within 1 of the closing's max ε (the three-part system: εX = 0, εC = 1), a coarser stride can never win through block absorption. Design F's own lead, the max-ε bookkeeping, is thereby closed for that system.

Start after L1's statements compile, or build against its frozen signatures.

- **(a)** `tripleStep_det`: destructure the step into its four component equations as `tripleCert` does (OpenLaxComposition.lean:803), then `quad_eq`. `tripleStep_live`: `b := ((), ((), ((), ())))` or whatever the label type is; read `closedMacroProcess` (PolyComposition.lean:2509) and `listPortProcess` first. The start epoch term is the one in `three_part_fine_certificate` (OpenLaxComposition.lean:~905).
- **(b)** The coarsened `gain + ε` is the beta-redex `g (iterMap g n Δ)`. Bridge with `Nat.le_of_eq (Viability.iterMap_succ_apply g n Δ)` or `show`, not `rw`.
- **(c)** Proof outline:
  - let `rExc := iterMap (closePathStepGain …) n Δ`; then `Δ ≤ rExc` by `le_iterMap_of_le` with `le_closePathStepGain`, so `Δ ≤ rExc + δ`;
  - take the X side with `le_natMax_left`;
  - with `c := natMax εX εC − εX`: `εX + c = natMax …` by `Naturals.add_sub_of_le`, and `c ≤ 1` from `gapX`;
  - apply `iterMap_absorb_slack` at `g r := simX.gain r (simC.drawMod (rExc + δ)) + simX.ε`;
  - lower the draw radius by `gain_mono` and `drawMod_mono`;
  - the same for C, then `natMax_le`.
- **(d)** A direct Trace induction mirroring the present `held_chain` (the IH at t+1, realigned by `Nat.succ_add`) is preferred over the `blockAdvance` plumbing. (d) is last and may be left out with a report if the lane runs long.
- **Checks:** one compile-only scratch build of this module in an overlay with `lake +leanprover/lean4:v4.30.0-rc2`; no full suite. Existing instances keep every number.

## Dropped

- **A: the headline 'settled as never' and the boundary worded as 'coarse gains free'**: The coarse object is built only from its source's data, so 'never needed' holds by construction. The boundary holds only because the wide block-0 epochs are held. I checked the attack's counterexample by hand against `orbit`, `R` and `M`: orbit-narrowed epochs with α ≡ 1 certify 39 ≤ x at unit stride and Δ = 1 with the same macro, reading, metric and certificate. Both are replaced in L1 and L4 by the true statements.
- **A: coarsen_fine_certificate and three_part_coarsened_lax_kernel**: The first is an existential that `kernel_iff_certificate` gives from any kernel; the explicit set is L3's `blockSet`. The second duplicates `three_part_stride_one_seven`, which proves the stronger `closedGuard`.
- **B: DrawLip per-site modulus laws and nestHideMod_eq**: It moves no number and changes no closing; it is a consolidation plus one equality between two hand recursions. Its headline claim, that the uniform discipline is the constant case, is false in general: 29 against 36 at depth 1. The designer and the attacker both say it lands best folded into the next substantive SealedLaxComposition change, and none is in this round. Kept on the board with the settled combination rule: sum at a pair, restriction at a seal, uniform only by domination.
- **C: moving length_snoc/trace_snoc; certifiedSet_not_invariant; blockSets_not_pooled; block_certificate**: The move is not needed. `certifiedSet_not_invariant` is an artifact of the clock-pinned epoch. `blockSets_not_pooled` is `needed` applied to one set. `block_certificate` overlaps `member_certificate`.
- **C: comp for PathLaxSim; hide and SealTree on paths**: No instance needs either. The obstruction list in the design mixes two different designs (lower LaxSim against lower PathLaxSim). Seal-then-coarsen is argued, not built, and omits `epochQ_step`. Recorded as open with corrected premise lists.
- **D: unitSim, unit_not_certifies, unit_absorb_fails, and crediting KERNEL.md's narrowing to them**: The hypotheses of `stride_needed` are met by a family with `Epoch := False`, so "an instance" carries no content. `unitSim` fails at absorption without `stride_needed`. The family-level answer is the landed pair `stride_needed` and `uniform`.
- **D: LaxSim.unit_stride_switching_kernel as a theorem; closed_path_dwell_lax_kernel; 'three_part_stride_two_lax_kernel is the one-member case'**: The first two are re-packings. The third is false as stated: the dwell kernel is of the clocked law. L4's `kernel_of_dwell` gives the honest direction.
- **E: BlockLaxSim / SubstrateBlockSim / OpenSubBlockSim via extends; shared compose; retiring laxSim_trace_epoch now**: It is a structural subtraction with no new law.
- Its `rfl` lemmas restate their own definitions.
- Its main claim is false for family 1: `LaxSim` adds three fields, not one.
- It adds three auto-generated `propext` `.injEq` declarations to the core.
- It rewrites MultiScaleViability and PolyComposition, colliding with L3 and rebuilding the widest cone a second time.

`laxSim_trace_epoch` has no caller; it retires with the next PolyComposition change, and this round makes none. Revisit E's narrow half (`OpenSubBlockSim` with the shared compose), or the attack's `PathLaxSim.toLax` round trip, in a round that already touches PolyComposition.
- **F: relational path layer (Mid), time-exact letters, sampled-epoch coarsening, pick/hold**: No consumer: every existing macro is deterministic by `rfl` and every epoch at the substrate and open level ignores time. The layer is 600–800 lines in PolyComposition's cone and changes no number. Also dropped are the lead "max-ε bookkeeping may let stride 2 absorb in the three-part system", which L2(c) closes, and the sentence "heldRel is heldMacro under det", which is only an inclusion.

## Kept open

1. **Is a coarser stride ever needed for one process and one guard?** This is with a stride-compatible macro, reading and metric held and the epochs and gains free. No theorem either way was found in what was read. After this round it is narrowed three ways:
   - never relative to a simulation's own coarsenings (L1);
   - never through block absorption in closings with ε gaps of at most 1 (L2);
   - on `SwitchedDrainWitness` it is relative to the epoch domain (L4).

   The remaining routes are the certificate's reachable set and the path-measured margin. For families with common epochs the answer is yes, from the landed `stride_needed` with `uniform`; KERNEL.md §2.3 can be narrowed to that through the batch.
2. **Why the parts-first route gives 190.** The cause (`β_ge_left` forcing `max(r, g r) + ε` where the iterate peak gives 7) stays arithmetic outside Lean. Tightening `closePathStepGain` with `peakIter` is a PolyComposition change.
3. **Joining the dwell law with CausalAbstraction's block-aligned switching.** The lead is step maps from `scheduledProcess` and `sampledFeedbackProcess` into `dwellLaw`, with `LaxCausalAbs.toLaxSim` as a common-epoch family. It needs an import between the two modules and a lemma that `coarsenIndex` changes only at block starts. Not verified here.
4. **A coupled family at stride 2 or more, as an instance.** The path dwell law is proved in L4. A two-channel family on the `StrideTwoWitness` data would show it applies, not that it is needed; a coupled needed-instance is a row of its own.
5. **comp for PathLaxSim.** Two routes:
   - lower `LaxSim`, upper `PathLaxSim`: needs a placement map or a block-indexed `mid`;
   - lower `PathLaxSim`: needs a start macro epoch at every upper block (no `epoch_proj` under a Kinv-carrying `EpochQ`) and a lower-drift premise.
6. **Path hide and SealTree.** Seal-then-coarsen is argued for parts that meet all four `coarsenPath` premises, including `epochQ_step`. The closing would be a new call of `closed_path_lax_kernel`, not a case of `sealTree_closed_lax_kernel`.
7. **B's per-site modulus laws**, and the real frontier they point to: a `SubstrateLaxSim` with a per-site radius.
8. **E's base structures and the retirement of `laxSim_trace_epoch`**, with the next PolyComposition change.
9. **F's relational paths, time-exact letters, and `hold`.** `hold` is argued irreducible, not proved. If `pick` is recorded it must include `∃ b, RX.step q (h, b) (stepQ q h)`.
10. **Plain coarsening for a relational macro**, and whether `SubstrateLaxSim.coarsenPath` and `OpenSubLaxSim.coarsenPath` can become cases of `LaxSim.coarsen` after a closing.
