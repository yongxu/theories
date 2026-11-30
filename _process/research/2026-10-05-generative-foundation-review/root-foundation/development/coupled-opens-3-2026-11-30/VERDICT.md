# Row CL3: the design round's verdict

Five designers, five adversarial readers and a verdict on Fable, all reading the Lean only; nothing was built in this round. The full designs, attacks and verdict are in [design-round.json](design-round.json).

## Summary

Verdict for row CL3's design round. Nothing was built or run; claims that decide the choice were checked by reading the Lean on claude/cl3-20261130 (HEAD 705bc2c3c8, above CL2's 341f578bfe) in /Users/ren/theories/.claude/worktrees/full-review-20261129.

Build four items in four parallel lanes, plus one small sequential witness:
- B (lane STRIDED) is the main result. I confirmed at StridedLaxComposition.lean:658/663 that coarsenPath sets `β := natMax rX (gain rX rH)` and `η := simX.ε`, while its own path_step proof holds `≤ gain + ε` and then weakens it. Moving the slack inside the max is a body-only change in a leaf module. It turns the parts-first 190/189 into 191, makes closePathStepGain's iterates equal LaxCoarsening's peakIter, and completes coarsened_closed_absorb_unit to an iff at drift 0. The iff is renamed to say what it proves (absorption, not "commute"). I added a general radius law so triple2_radius/pair2_radius are calls and not decided coincidences, and a general inequality that makes the diagnosis a Lean fact.
- E (lane TUBE, new leaf module StrideTube) closes the question KERNEL §2.3 lists as not yet proved, in both classes. The path-class characterization leads, with stride-independence as its corollary. The one-step restart law becomes a call of LaxSim.unit_chain. The witness is worded "needed for the held fine step swapQ".
- D (lane ALIGNED, FamilyLaxViability) is built with the attack's fixes: a witness LaxCausalAbs so the general theorem is called, sampled_kernel mandatory, the off-grid obstruction also in dwell-law language, and a menu ν.
- A (lane VERTICAL, MultiScaleViability) is reduced to the triangle-only core, LaxSim.compPath and the rfl equation comp_toPath, with compOf's proof fields rerouted. Its cone is affordable because CL2's MultiScaleViability change (+235 lines) is not on main and lands in the same train. The tower witness (CertifiesAt only, no contrast clause) is a stage-2 append to LaxCoarsening.

Dropped or deferred:
- C is deferred. B changes coarsenPath's values, so C's frozen numbers (radius 12, floors 188/173) become false; two of its statements were ill-typed or schematic; its headline kernel is dominated by sealed_pair_lax_kernel. Its redesign on top of B is recorded in kept_open.
- A's route 2 (PathLaxSim.comp with drift) and its symmetric-metric contrast clause are dropped.

No existing public statement changes outside eight StrideTwoWitness statements, three of which B makes false. PolyComposition, SealedLaxComposition and CausalAbstraction are untouched, so laxSim_trace_epoch stays for the next PolyComposition edit.

## Lanes and build order

**Stage 0.** The row is already claimed (CL3). Each implementer is told what we are doing (the task's first two paragraphs) and the machine rule: focused compiles only, in an overlay under tmp/ with `lake +leanprover/lean4:v4.30.0-rc2`; never bare lake; never in a linked worktree; check uptime, memory_pressure and running builds first; three-slot queue; no full suite.

**Stage 1 — four lanes in parallel, disjoint files, all based on 705bc2c3c8.**
- VERTICAL: `Becoming/MultiScaleViability.lean` only.
- STRIDED: `Becoming/LaxCoarsening.lean` (one appended theorem) and `Becoming/StridedLaxComposition.lean`.
- ALIGNED: `Becoming/FamilyLaxViability.lean` only (adds `import Becoming.CausalAbstraction`).
- TUBE: new `Becoming/StrideTube.lean` only.

No lane needs another lane's new declarations.
- STRIDED, ALIGNED and TUBE compile against the frozen MultiScaleViability.
- TUBE imports LaxCoarsening and FamilyLaxViability but uses only declarations that exist at 705bc2c3c8, and those lanes only append.
- Within STRIDED the order is B1 → B2 → B3 → B4 → B5 → B6 → B7 → B8. B7 depends on B2; the laws B4–B6 depend on B1–B3.

**Stage 2 — join, in one integration overlay.**
1. Merge VERTICAL first and compile MultiScaleViability.
2. Merge the other three and compile LaxCoarsening, FamilyLaxViability, StridedLaxComposition and StrideTube (the union of the lanes' focused modules), plus LaxChain and CausalAbstraction as the defeq-sensitive importers of the compOf rerouting.
3. The integrator, not a lane, adds the root import of `Becoming.StrideTube` in Becoming.lean and its CORE entry in check_becoming.py.
4. Then VERTICAL-2, the `PathTowerWitness` section appended to LaxCoarsening. It is sequential: it needs compPath from VERTICAL and the file from STRIDED, and it may slip a round without blocking.

**Stage 3 — reads, then freeze.**
- An independent read of each lane's tellings against the wording falsifiers. Readers read code and do not run tests.
- Axiom reports on the five modules.
- The statement-unchanged script. Expected differences: exactly the eight StrideTwoWitness statements.

**The train.** Shared with CL2 since CL3 sits above it: one core run over MultiScaleViability's cone, `proof_uses.py` after the core run and before the render, bindings for the new module, the render.

**Tellings through the batch.** KERNEL.md §2.3 and its zh edition (the 190 sentence; the "not yet proved" stride sentence; one clause for the aligned controllers), and the coupled-laxity and lax-multi-scale-viability records.

The full gate is deferred to the end of the phase; nothing in this verdict was built or run.

## STRIDED: B: the slack inside the excursion max in coarsenPath; the peak law; closing absorption of coarsened parts iff the unit closing's (191 on both routes)

Modules: Becoming/LaxCoarsening.lean (one appended theorem after peakIter_le_of_absorb), Becoming/StridedLaxComposition.lean

### Frozen statements

```lean
All binder blocks `{…}`/`(simX … stepQC)` below are verbatim those of the existing `coarsened_closed_absorb_unit` (StridedLaxComposition:973) unless shown.

(B1) LaxCoarsening, after peakIter_le_of_absorb:
```lean
theorem iterMap_eq_peakIter {f g : Nat → Nat} (mono : ∀ {a b}, a ≤ b → f a ≤ f b)
    (hg : ∀ x, g x = CoreHelpers.natMax x (f x)) :
    ∀ n r, Viability.iterMap g n r = peakIter f n r
```

(B2) Bodies only, types byte-identical. In `SubstrateLaxSim.coarsenPath`:
```lean
  β rX rH := CoreHelpers.natMax rX (simX.gain rX rH + simX.ε)
  β_mono hX hH := CoreHelpers.natMax_le (Nat.le_trans hX (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans (Nat.add_le_add_right (simX.gain_mono hX hH) simX.ε) (CoreHelpers.le_natMax_right _ _))
  β_ge_left _ _ := CoreHelpers.le_natMax_left _ _
  η := 0
  -- path_step, last line:
    exact Nat.le_trans d₁ (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (Nat.le_add_right _ 0))
```
The same four fields and last line in `OpenSubLaxSim.coarsenPath`, with simA and (r, rX).

(B3) New general laws on any path simulations (implicit binders verbatim those of PolyComposition's `le_closePathStepGain`):
```lean
theorem add_eta_le_closePathStepGain (simX : SubstratePathSim G envDraw jointAdm RX πX σ MX)
    (simC : OpenSubPathSim C tol obs RC πC drawQ σ MC MX πX simX.EpochX simX.EpochQX) (δ r : Nat) :
    r + simX.η ≤ closePathStepGain simX simC δ r ∧ r + simC.η ≤ closePathStepGain simX simC δ r

theorem closePathStepGain_iterMap_eq_of_le (simX : SubstratePathSim G envDraw jointAdm RX πX σ MX)
    (simC : OpenSubPathSim C tol obs RC πC drawQ σ MC MX πX simX.EpochX simX.EpochQX) (δ : Nat)
    {Δ : Nat} (step : closePathStepGain simX simC δ Δ ≤ Δ) :
    ∀ m, Viability.iterMap (closePathStepGain simX simC δ) m Δ = Δ
```
The first comes from the two `β_ge_left` fields. The second is Nat.le_antisymm of natOrderedScale.iterMap_le_of_absorb (via closePathStepGain_mono) and le_iterMap_of_le (le_closePathStepGain …).

(B4) The peak law, after coarsened_closed_absorb_unit; binders of coarsened_closed_absorb_unit through `stepQC`, then:
```lean
theorem closePathStepGain_coarsenPath_eq_peakIter … (n δ : Nat) :
    ∀ m r, Viability.iterMap (closePathStepGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ) m r =
      peakIter (fun x => CoreHelpers.natMax (simX.gain x (simC.drawMod (x + δ)) + simX.ε)
        (simC.gain x (x + δ) + simC.ε)) m r
```
A call of iterMap_eq_peakIter.

(B5)
```lean
theorem coarsened_closing_of_unit … (n δ Δ : Nat)
    (absorb : CoreHelpers.natMax (simX.gain Δ (simC.drawMod (Δ + δ))) (simC.gain Δ (Δ + δ)) +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ ∧
      Viability.iterMap (closePathStepGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ) n Δ = Δ
```
No gap premise. The second conjunct must be a call of closePathStepGain_iterMap_eq_of_le.

(B6) Two iffs at drift 0 (binders as coarsened_closed_absorb_unit, with `(n Δ : Nat) (gapX) (gapC)`):
```lean
theorem coarsened_closing_absorb_iff … (n Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε simC.ε ≤ simX.ε + 1)
    (gapC : CoreHelpers.natMax simX.ε simC.ε ≤ simC.ε + 1) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) 0 (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ ↔
      CoreHelpers.natMax (simX.gain Δ (simC.drawMod Δ)) (simC.gain Δ Δ) +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ
```
- mp MUST be the existing `coarsened_closed_absorb_unit` at δ = 0.
- mpr is `(coarsened_closing_of_unit … n 0 Δ h).1`.

`close_coarsen_absorb_iff` is the design's `close_coarsen_commute` statement verbatim under this name: binders `(c : OpenComposition.InterfaceContract C init) (obs) (channel : Bool → Nat → Env → Bool) simX … stepQC (stepCl : QX × QC → QX × QC) (detCl : ∀ q b q', (closedMacroProcess RX RC drawQ).step q b q' → q' = stepCl q) (n Δ) (gapX) (gapC)`; simC typed at `c.tol`.
- LHS: parts-first absorption at Δ ∧ `iterMap (closePathStepGain X' C' 0) n Δ = Δ`.
- RHS: `((closed_laxSim ThreePartWitness.strict_id 1 ThreePartWitness.stride_id_le_one c obs channel simX simC).coarsen stepCl detCl n).α Δ + (…).ε ≤ Δ ∧ (…).β Δ = Δ`.
- Proof: coarsened_closing_absorb_iff and coarsened_closing_of_unit on the left; iterMap_absorb_iff, peakIter_le_of_absorb and le_peakIter on the right.

(B7) StrideTwoWitness statements retargeted (the only existing statements that change):
- triple2_radius: `… (2 - 1) 7 = 7`, proved as `closePathStepGain_iterMap_eq_of_le simX240x2 tripleSim2 0 (by decide) (2 - 1)`.
- pair2_absorb: `closePathBlockGain simX240x2 tripleSim2 1 2 7 + … ≤ 7`.
- pair2_radius: `… 1) (2 - 1) 7 = 7`, by the same call at δ = 1.
- uniform_drift_absorb_fails: `Δ ≤ 122` (inner `Δ < 123`).
- triple2_margin: floor 191.
- three_part_stride_two_lax_kernel: `fun _ => 191`.
- pair2_margin: radius 7, floor 191.
- three_part_drift_one_lax_kernel: floor 191, Δ argument 7.
- Byte-identical statements whose `decide` re-runs: triple2_absorb, triple2_absorb_fails_six (docstring values become 4,5,5,5,5,6,7), triple2_drift, pair2_drift.

(B8) Evaluated case of the iff, in StrideTwoWitness; statements as in the design:
- `listPartStep`, `listPart_det`, `listPart_epochStep`, `tripleCoarse`.
- `three_part_close_coarsen_seven : (closePathBlockGain simX240x2 tripleCoarse 0 2 7 + natMax simX240.ε (composeListSim …).ε ≤ 7 ∧ iterMap (closePathStepGain simX240x2 tripleCoarse 0) 1 7 = 7) ∧ ((tripleClosedSim.coarsen tripleStep tripleStep_det 1).α 7 + (…).ε ≤ 7 ∧ (…).β 7 = 7)`.
- The `composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true) [(10, false), (10, false)]` term must be the literal sub-term of `ThreePartWitness.tripleClosedSim`'s definition.
- First conjunct by coarsened_closing_of_unit from triple_absorb_seven; second by `close_coarsen_absorb_iff.mp`.

Docstrings: rewrite the module header (~lines 61–88), both coarsenPath docstrings ("max r (gain r _ + ε)"), partPathSim, triple2_*, pair2_*, three_part_stride_one_seven and three_part_coarsened_certifies_191.
```

### Falsifier

Lean falsifiers:
- `decide` rejects any of these: radius step `closePathStepGain simX240x2 tripleSim2 0 7 ≤ 7`; the same at δ = 1, Δ = 7; pair2_absorb at 7; triple2_absorb at 7; non-absorption for Δ ≤ 122 at δ = 120; the values 4,5,5,5,5,6,7 below 7. Two independent out-of-Lean models gave these numbers; a disagreement means a field was misread and the 191 retarget fails, though the general laws would stand.
- Any proof elsewhere depending by rfl/decide on coarsenPath's old β/η. None found; coarsenPath has no user outside StridedLaxComposition.
- If, after the change, tripleSim2's one-step gain at 7 still exceeds 7, the diagnosis (slack outside the max) is wrong.

Wording falsifiers for docstrings and records:
- Do not say "close and coarsen commute". Say: at drift 0 with slack gaps ≤ 1, the closing of the coarsened parts absorbs at Δ exactly when the unit closing does, and exactly when the closed unit simulation read in blocks does; under absorption both in-block radii are Δ.
- Say that the macro certificates are not compared: held inputs against the iterated closed step.
- Say that at drift 0 the parts-first data feed closed_path_lax_kernel only for certificates whose states one fine macro step fixes, and that at δ > 0 only coarsened_closing_of_unit holds. Arithmetic outside Lean: at δ = 120, Δ = 7 closed-first absorbs and parts-first does not.
- Do not say three_part_stride_two_lax_kernel (built on tripleSim2, the compose of per-part coarsenings) is a case of the iff. Its absorption stays `decide`; only its radius is a call of the general radius law. three_part_close_coarsen_seven is about tripleCoarse, a different simulation with a different macro.
- "The 190 came from the slack placement" may be told only through add_eta_le_closePathStepGain: any part with η > 0 puts the one-step radius at least Δ + η.

### Notes for the implementer

- Init-only and empty axiom reports: no simp, omega or funext. iterMap_eq_peakIter takes `hg` pointwise for that reason. Use Naturals.* / CoreHelpers.* lemmas, with `if_pos`/`if_neg` on natMax.
- B4's `hg x`: `show natMax (natMax x a + 0) (natMax x b + 0) = natMax x (natMax a b)`, then natMax_assoc/comm and `natMax x x = x`.
- `closeBlockGain simX simC 1 r` must unfold to `natMax (simX.gain r (simC.drawMod r)) (simC.gain r r)` (`1 - 1`, `iterMap _ 0`); add `show` lines if elaboration balks.
- `ThreePartWitness.strict_id` / `stride_id_le_one` are used qualified inside the general theorem; mark them for a later move to the root namespace.
- If triple_absorb_seven's listSum/listMax form does not match composeListSim's fields in B8, prove that premise by `decide`.
- Do not touch PolyComposition or SealedLaxComposition.
- Owed after the build, through the batch and not by hand on generated pages:
  - KERNEL.md §2.3 and KERNEL.zh.md: the sentence that 190 "comes from coarsening the parts before closing them" becomes false.
  - The coupled-laxity record's 190/189 mentions.
- Checks: compile only LaxCoarsening and StridedLaxComposition in an overlay with `lake +leanprover/lean4:v4.30.0-rc2`, never bare lake and never in a linked worktree; axiom report; the statement-unchanged script, expecting exactly the eight listed changes. Check uptime and memory first; never start a second copy of a build. The full suite is deferred to the train.

## TUBE: E: a path closing along the iterates is a reading tube with its orbit margin, at every stride; the unit lax class must restart from every reading (needed for a held fine step)

Modules: Becoming/StrideTube.lean (new leaf; imports Becoming.LaxCoarsening, Becoming.FamilyLaxViability)

### Frozen statements

```lean
New module `Becoming.StrideTube`, `namespace Becoming`, `open Generative`, `universe u v w z`. Standing variables: `{S : Type u} {A : Type v} {Q : Type w} {B : Type z} {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}`.

```lean
theorem iterMap_add {X : Type u} (g : X → X) (m : Nat) :
    ∀ (n : Nat) (x : X), Viability.iterMap g (m + n) x = Viability.iterMap g n (Viability.iterMap g m x)

theorem block_decompose (n : Nat) : ∀ t : Nat, ∃ k i, i ≤ n ∧ t = (n + 1) * k + i

def ReadingTube (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (s₀ : S) (D : Nat) : Prop :=
  ∀ (w : List A) (s : S), Trace P s₀ w s → M.d (π s) (Viability.iterMap stepQ w.length (π s₀)) ≤ D

def OrbitMargin (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (G : S → Prop) (s₀ : S) (D : Nat) : Prop :=
  ∀ (t : Nat) (u : S), M.d (π u) (Viability.iterMap stepQ t (π s₀)) ≤ D → G u

def IterCertifies (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (n : Nat)
    (G : S → Prop) (s₀ : S) (Δ : Nat) : Prop :=
  ∃ sim : PathLaxSim P (detProcess (Viability.iterMap stepQ (n + 1))) π (fun k => (n + 1) * k) M,
    (∀ q i, i ≤ n → sim.mid q i = Viability.iterMap stepQ i q) ∧ sim.CertifiesAt G s₀ Δ

def PathLaxSim.tiedSet (sim : PathLaxSim P R π σ M) (stepQ : Q → Q) (n : Nat) (s₀ : S) (Δ : Nat) :
    Nat → S → Prop :=
  fun t s => ∃ (k i : Nat) (u : S) (w : List A), i ≤ n ∧ t = (n + 1) * k + i ∧
    sim.Epoch (σ k) u ∧ sim.EpochQ k (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) ∧
    M.d (π u) (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) ≤ Δ ∧ w.length = i ∧ Trace P u w s
```
`PathLaxSim.tiedSet_start`, `tiedSet_step`, `tiedSet_tube`: exactly as in the design (premises hσ0 / hσ, orbit-only det, absorb / orbit-only hmid).

```lean
theorem PathLaxSim.certifiesAt_tube (sim : PathLaxSim P R π σ M) (stepQ : Q → Q) (n : Nat)
    (hσ : ∀ k, σ k = (n + 1) * k) {s₀ : S}
    (det : ∀ k b q', R.step (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) b q' →
      q' = Viability.iterMap stepQ ((n + 1) * (k + 1)) (π s₀))
    (live : ∀ k, ∃ b, R.step (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) b
      (Viability.iterMap stepQ ((n + 1) * (k + 1)) (π s₀)))
    (hmid : ∀ k i, i ≤ n → sim.mid (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) i =
      Viability.iterMap stepQ ((n + 1) * k + i) (π s₀))
    {G : S → Prop} {Δ : Nat} (h : sim.CertifiesAt G s₀ Δ) :
    ReadingTube P π M stepQ s₀ (sim.β Δ + sim.η) ∧ OrbitMargin π M stepQ G s₀ (sim.β Δ + sim.η)

def tubeSim (P) (π) (M) (stepQ : Q → Q) (s₀ : S) (D : Nat) (tube : ReadingTube P π M stepQ s₀ D) (n : Nat) :
    PathLaxSim P (detProcess (Viability.iterMap stepQ (n + 1))) π (fun k => (n + 1) * k) M
  -- Epoch t s := ∃ w, w.length = t ∧ Trace P s₀ w s; EpochQ k q := q = iterMap stepQ ((n+1)*k) (π s₀);
  -- α _ := D; β _ := D; ε := 0; η := 0; mid q i := iterMap stepQ i q

theorem tubeSim_certifiesAt … (tube : ReadingTube P π M stepQ s₀ D) (margin : OrbitMargin π M stepQ G s₀ D) (n : Nat) :
    (tubeSim P π M stepQ s₀ D tube n).CertifiesAt G s₀ D

theorem iterCertifies_of_tube … (tube) (margin) (n : Nat) : IterCertifies P π M stepQ n G s₀ D

/-- the headline: a characterization -/
theorem iterCertifies_iff_tube (P) (π) (M) (stepQ : Q → Q) (n : Nat) (G : S → Prop) (s₀ : S) :
    (∃ Δ, IterCertifies P π M stepQ n G s₀ Δ) ↔
      ∃ D, ReadingTube P π M stepQ s₀ D ∧ OrbitMargin π M stepQ G s₀ D

/-- corollary; renamed from the design's stride_free -/
theorem iterCertifies_stride_iff (P) (π) (M) (stepQ) (G) (s₀) (n m : Nat) :
    (∃ Δ, IterCertifies P π M stepQ n G s₀ Δ) ↔ (∃ Δ, IterCertifies P π M stepQ m G s₀ Δ)

theorem PathLaxSim.certifiesAt_every_stride (sim : PathLaxSim P R π σ M) (stepQ) (n) (hσ) {s₀} (det) (live) (hmid)
    {G} {Δ} (h : sim.CertifiesAt G s₀ Δ) (m : Nat) : IterCertifies P π M stepQ m G s₀ (sim.β Δ + sim.η)
```

The restart law. `unit_step` MUST be a call of `LaxSim.unit_chain` at the one-letter trace `.cons step (.nil _)`:
```lean
theorem LaxSim.unit_step (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {t : Nat} {s s' : S} {a : A} {q : Q} {r : Nat}
    (ep : sim.Epoch t s) (epQ : sim.EpochQ t q) (d : M.d (π s) q ≤ r) (step : P.step s a s') :
    M.d (π s') (stepQ q) ≤ sim.α r + sim.ε

theorem LaxSim.unit_restart_defect (sim : LaxSim P R π id M) (stepQ) (det) {t} {s s'} {a}
    (ep : sim.Epoch t s) (step : P.step s a s') : M.d (π s') (stepQ (π s)) ≤ sim.α 0 + sim.ε
  -- unit_step at q := π s (epoch_proj), r := 0 (M.refl)

theorem LaxSim.UnitCertifiesAt.restart_defect (sim : LaxSim P R π id M) (stepQ) (det) {G} {s₀} {Δ}
    (h : sim.UnitCertifiesAt G s₀ Δ) :
    ∀ (w : List A) (s s' : S) (a : A), Trace P s₀ w s → P.step s a s' → M.d (π s') (stepQ (π s)) ≤ Δ
```

Witness, in `namespace SwitchedDrainWitness` reopened in this module:
```lean
def swapQ (c : Nat) : Nat := cond (c == 39) 42 (cond (c == 42) 39 c)
theorem swapQ_swapQ : ∀ c, swapQ (swapQ c) = c
theorem R_square : ∀ c b c', R.step c b c' → c' = Viability.iterMap swapQ 2 c
theorem orbit_swap : ∀ t, Viability.iterMap swapQ t 40 = 40

/-- B₁ and R₁ as binders of the theorem, not under a conjunction -/
theorem swap_unit_never_closes {B₁ : Type z} (R₁ : Process Nat B₁)
    (det₁ : ∀ c b c', R₁.step c b c' → c' = swapQ c) (sim₁ : LaxSim (P true) R₁ π₀ id M) (Δ : Nat) :
    ¬ sim₁.UnitCertifiesAt guardS s₀ Δ

theorem stride_needed_for_swap_step :
    (∀ c b c', R.step c b c' → c' = Viability.iterMap swapQ 2 c) ∧
    LaxSim.Certifies (fun _ : Unit => sim true) guardS s₀ ∧
    LaxSim.Certifies (fun _ : Unit => narrowSim) guardS s₀
  -- third conjunct := narrow_unit_certifies: the identity, the other square root of R, closes at unit stride

theorem swap_unit_path :
    IterCertifies (P true) π₀ M swapQ 0 guardS s₀ 1 ∧
    ∀ sim₀ : PathLaxSim (P true) (detProcess (Viability.iterMap swapQ 1)) π₀ (fun k => (0 + 1) * k) M,
      ¬ sim₀.CertifiesAt guardS s₀ 0
```

No existing statement or body changes.
```

### Falsifier

Lean falsifiers:
- certifiesAt_tube needs more than orbit-only det/live/hmid (for example premises everywhere, or α_mono/β_mono/β_ge_id). Then swap_unit_path does not follow, because toPath's mid differs from the iterates at q = 39, and the characterization holds only on a narrower class.
- swap_unit_never_closes fails to build. The chain is: reach (40,0) → (39,1) → (40,2); defect `swapQ 39 - 40 = 2 ≤ Δ`; margin at 40 with u = (38, 0) gives guardS (38,0), false.
- R_square holds only on the orbit. Then the stride-2 side would not hold the same macro.

Wording falsifiers:
- Never write "a coarser stride is never needed" without its class. Lead with the characterization, and say the stride-independence follows because the in-block path is pinned to the iterates of the held step and epochs and gains are free. Constant gains make absorption vacuous in tubeSim, so this closing notion measures no contraction.
- Do not say "the unit stride pays in radius". The guard-facing margin radius β Δ + η is unchanged under transfer; only the block-start radius rises to it, and swap_unit_path's second half shows that rise cannot be avoided at 0.
- "Needed" is for the held fine step swapQ, always beside narrow_unit_certifies. With the coarse macro R held, the stride is not needed on this witness.
- Do not say "settles both routes CL2 left". The path-margin route is settled, the reachable-set route is settled in the path class only, and the lax-class iff stays open.
- Do not say unit_absorb_forced is an instance of unit_restart_defect. It is an instance of unit_step at a wide macro value, and re-proving it as a call is a later FamilyLaxViability body change, not in this lane.

### Notes for the implementer

- About 480 lines.
- Axiom hygiene:
  - No simp or omega.
  - swapQ_swapQ by cases on `(c == 39)`/`(c == 42)` with `Nat.eq_of_beq_eq_true` (already used in a core module). Fallback: a stride-2 LaxSim onto `detProcess (iterMap swapQ 2)` with orbit-narrowed epochs.
  - Re-make the private `lt_or_eq_of_le_nat` locally if needed.
  - Use a project lemma or a 3-line induction for `0 + n = n` if `Nat.zero_add`'s report is not empty.
- Defeqs relied on:
  - `(n+1)*(k+1)` against `(n+1)*k + (n+1)` by Nat.mul_succ, as coarsen_block_length uses.
  - `iterMap f 1 r` reducing to `f r` (tail-recursive iterMap) in unit_step.
  - `2 * k` against `(1+1) * k` for σ₂; fallback `hσ := fun k => congrArg (· * k) rfl`.
- tiedSet_step follows the proof pattern of PathLaxSim.blockSet_invariant (MultiScaleViability:415); say in its docstring that tiedSet is the time-exact refinement of blockSet along a deterministic orbit. This is stated, not proved as an equality.
- Every `LaxSim.coarsen` meets IterCertifies' mid clause by rfl; say so in the module docstring as the class's non-emptiness.
- This lane reads only existing declarations of LaxCoarsening and FamilyLaxViability, which the other lanes only append to, so it compiles in an overlay against the frozen tree in parallel with them.
- Root import in Becoming.lean, the CORE entry in check_becoming.py (one more than main's at landing) and the README/regions listing are done at the join by the integrator, not in the lane.
- Compile only this module in an overlay with `lake +leanprover/lean4:v4.30.0-rc2`; full suite deferred to the train.
- Owed telling: KERNEL.md §2.3's "Not yet proved: … whether a coarser stride is ever needed for one process with its epochs and gains free" is replaced by the settled pair with the classes named, in both languages.

## ALIGNED: D: block-aligned controllers as sub-laws of the dwell law; one certificate of the pooled menu macro keeps every controller that switches only on a sub-grid; on-grid keeps, off-grid with blocks no shorter drains

Modules: Becoming/FamilyLaxViability.lean (gains `import Becoming.CausalAbstraction`; a new section after `end Dwell`; additions inside `namespace SwitchedDrainWitness`)

### Frozen statements

```lean
No existing statement changes.

```lean
private theorem coarsenAux_below {σ : Nat → Nat} (strict : Strict σ) {t : Nat} (lt : t < σ 0) :
    ∀ n, coarsenAux σ t n = 0

theorem coarsenIndex_succ {σ : Nat → Nat} (strict : Strict σ) (t : Nat) :
    coarsenIndex σ (t + 1) = coarsenIndex σ t ∨ ∃ k, σ k = t + 1

theorem scheduledProcess_dwell_step {S : Type u} {A : Type v} {I : Type x}
    {C : CausalSystem S A I} {σ : Nat → Nat} (strict : Strict σ) (sched : Nat → I) :
    ∀ ts a ts', (C.scheduledProcess σ sched).step ts a ts' →
      (dwellLaw C.proc σ).step (ts.2, ts.1, sched (coarsenIndex σ ts.1)) a
        (ts'.2, ts'.1, sched (coarsenIndex σ ts'.1))

theorem sampledFeedbackProcess_dwell_step {S : Type u} {A : Type v} {I : Type x} {Q : Type w}
    (C : CausalSystem S A I) (σ : Nat → Nat) (π : S → Q) (κ : Q → I) :
    ∀ st a st', (sampledFeedbackProcess C σ π κ).step st a st' →
      (dwellLaw C.proc σ).step (st.2.2, st.1, st.2.1) a (st'.2.2, st'.1, st'.2.1)

def LaxSim.widen {P : Process S A} {R R' : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (incl : ∀ q b q', R.step q b q' → R'.step q b q') : LaxSim P R' π σ M
  -- every field sim's; sim_block maps the macro step through incl

/-- One certificate of the pooled menu macro keeps every controller that switches only on a sub-grid. -/
theorem LaxCausalAbs.aligned_kernel {S A I Q B J} {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {σ : Nat → Nat} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω σ M) {ι : Type _} (ν : ι → I)
    {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate (pooledLaw (fun j => C₂.proc (ω (ν j)))) guardQ K)
    (Δ : Nat) (absorb : lc.α Δ + lc.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ lc.β Δ + lc.η → guardS u)
    {s₀ : S} (epoch₀ : lc.Epoch (σ 0) s₀) (init : K (π s₀))
    {σ' : Nat → Nat} (starts : ∀ j, ∃ k, σ' j = σ k)
    {T : Type _} {L : Process T A} (f : T → S × Nat × ι)
    (map : ∀ x a x', L.step x a x' → (dwellLaw (fun j => C₁.proc (ν j)) σ').step (f x) a (f x'))
    {x₀ : T} {m : ι} (start : f x₀ = (s₀, σ 0, m)) :
    Viability.Kernel L (fun y => guardS (f y).1) x₀
```
Proof of aligned_kernel: one call each of
- `LaxSim.dwell_lax_kernel` at `sim := fun j => (lc.toLaxSim (ν j)).widen (fun _ _ _ st => ⟨j, st⟩)`, with `common := ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩` and bounds lc.α lc.β … by le_refl;
- `dwell_kernel_of_starts starts`;
- `Viability.kernel_of_stepMap f map`, transported along `start`.

Cases (both mandatory, at `ν := id`):
```lean
theorem LaxCausalAbs.sampled_kernel (lc : LaxCausalAbs C₁ C₂ π ω σ M) {guardQ K} {guardS}
    (cert : Viability.Certificate (pooledLaw (fun i => C₂.proc (ω i))) guardQ K)
    (Δ : Nat) (absorb : lc.α Δ + lc.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ lc.β Δ + lc.η → guardS u)
    {s₀ : S} (epoch₀ : lc.Epoch (σ 0) s₀) (init : K (π s₀))
    {σ' : Nat → Nat} (starts : ∀ j, ∃ k, σ' j = σ k) (h0 : σ' 0 = σ 0)
    {Q' : Type _} (π' : S → Q') (κ' : Q' → I) (i₀ : I) :
    Viability.Kernel (sampledFeedbackProcess C₁ σ' π' κ') (fun st => guardS st.2.2) (σ' 0, i₀, s₀)

theorem LaxCausalAbs.scheduled_kernel (lc) (cert) (Δ) (absorb) (margin) {s₀} (epoch₀) (init)
    {σ' : Nat → Nat} (strict' : Strict σ') (starts : ∀ j, ∃ k, σ' j = σ k) (h0 : σ' 0 = σ 0)
    (sched : Nat → I) :
    Viability.Kernel (C₁.scheduledProcess σ' sched) (fun ts => guardS ts.2) (σ' 0, s₀)
```

Inside `namespace SwitchedDrainWitness`:
```lean
def Csys : CausalSystem (Nat × Nat) Unit Bool := ⟨P, false⟩
def Cmacro : CausalSystem Nat Unit Bool := ⟨fun _ => R, false⟩
/-- the family as one lax causal abstraction; every field from `sim` -/
def lcW : LaxCausalAbs Csys Cmacro π₀ id σ₂ M
theorem pooled_kcert : Viability.Certificate (pooledLaw (fun i : Bool => Cmacro.proc (id i))) guardQ K
def σ₃ : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * k + 3
def κ₃ (x : Nat) : Bool := !(Nat.beq x 39)
theorem σ₃_long : ∀ k, σ₃ k + 2 ≤ σ₃ (k + 1)
theorem off_grid_leaves :
    Reach (sampledFeedbackProcess Csys σ₃ π₀ κ₃) (σ₃ 0, κ₃ (π₀ s₀), s₀) (4, false, (38, 4)) ∧ ¬ guardS (38, 4)
theorem dwell_off_grid_leaves : ¬ Viability.Kernel (dwellLaw P σ₃) (fun x => guardS x.1) (s₀, 0, true)

/-- Sample on the grid; holding long enough is not enough (on this family). -/
theorem on_grid_not_off_grid :
    (∀ (σ' : Nat → Nat), (∀ j, ∃ k, σ' j = σ₂ k) → σ' 0 = 0 →
      ∀ {Q' : Type} (π' : Nat × Nat → Q') (κ : Q' → Bool) (i₀ : Bool),
        Viability.Kernel (sampledFeedbackProcess Csys σ' π' κ) (fun st => guardS st.2.2) (σ' 0, i₀, s₀)) ∧
    (∀ k, σ₃ k + 2 ≤ σ₃ (k + 1)) ∧
    ¬ Viability.Kernel (sampledFeedbackProcess Csys σ₃ π₀ κ₃) (fun st => guardS st.2.2)
        (σ₃ 0, κ₃ (π₀ s₀), s₀)
```
Required calls:
- The on-grid half MUST be `LaxCausalAbs.sampled_kernel lcW pooled_kcert 0 …`, so the chain is on_grid → sampled_kernel → aligned_kernel → dwell_lax_kernel. It must not go around through `dwell_kernel`.
- `pooled_kcert` is from `certificate_pooled_iff` and `kcert`.
- `dwell_off_grid_leaves` maps off_grid_leaves' reach through `sampledFeedbackProcess_dwell_step`.
```

### Falsifier

Lean falsifiers:
- `Nat.eq_of_beq_eq_true` or `Nat.lt_or_ge` carries an axiom. Fallbacks: a local beq-to-eq induction; a `Nat.decLe` split.
- The four off-grid steps do not evaluate by rfl. Hand-traced: coarsenIndex σ₃ 1 = 0, 2 = 0, 3 = 1, 4 = 1; σ₃ 1 = 3; states (0,true,(40,0)) → (1,true,(39,1)) → (2,true,(40,2)) → (3,false,(39,3)) → (4,false,(38,4)). Fallback: `coarsenIndex_eq` with `Strict σ₃` from σ₃_long.
- lcW's fields are not defeq to `sim`'s independently of the member. Then lcW needs explicit field proofs.

What would count against its use: no LaxCausalAbs with intervention-dependent macros whose pooled or menu-pooled macro has a certificate. None exists in the repository: lcW's macro family is constant, and PositiveCoupledFeedbackWitness has no pooled certificate. The record must list that as owed.

Wording falsifiers:
- Do not say the old transfers became cases of the dwell law. `laxCausal_sampledFeedback_kernel_transfer` (ball_closed) and `laxCausal_openLoop_kernel_transfer` stay separate, with weaker, policy-specific premises.
- Do not say "statements neither side has" without the slice. New only where σ' is a proper sub-grid of σ without a second abstraction (`LaxCausalAbs.comp` reaches σ₁∘σ₂ but needs one), or π' ≠ π, or i₀ ≠ κ (π s₀), or the controller carries its own state T. On the slice σ' = σ, π' = π, i₀ = κ (π s₀), sampled_kernel follows from the old transfer, since a pooled certificate gives ball_closed.
- Say "on this family" for the on-grid/off-grid pair. Say "a schedule whose blocks are no shorter than σ₂'s but whose starts are off its grid can drain", never "any off-grid schedule drains". Argued by hand, not in Lean: a fixed period-2 offset does not drain here.
- "Robust certification": the certificate tolerates every intervention in the menu; feedback that relies on the policy stays with ball_closed.

### Notes for the implementer

- About 200 lines.
- FamilyLaxViability declares `universe u v w z x y`, and CausalAbstraction uses `u v w z u₁ v₁ w₁ u₂ v₂ w₂`. Declare extra universe names in the new section or use `Type _` as frozen; ι, T, Q' and J need levels free of the others.
- `kernel_of_stepMap` may need `(guard := fun x => guardS x.1)` named, as dwell_kernel_of_starts does.
- sampledFeedbackProcess_dwell_step's false branch follows the pattern at CausalAbstraction:798.
- Check name clashes from the new import (`length_snoc`, `trace_snoc` are top-level in CausalAbstraction; none seen by eye against FamilyLaxViability's private list lemmas).
- coarsenIndex_succ belongs beside coarsenIndex_eq in MultiScaleViability; say so in one docstring line, and do not move it (that file is lane VERTICAL's).
- Both modules are CORE and nothing in CausalAbstraction's import closure imports FamilyLaxViability (attack's grep), so no ring or cycle issue is expected. The implementer re-checks the cycle with a grep before building.
- This lane only appends to FamilyLaxViability, so lane TUBE's module (which imports it) is unaffected.
- Compile only FamilyLaxViability in an overlay with `lake +leanprover/lean4:v4.30.0-rc2`; axiom report; statement-unchanged script. Full suite deferred to the train.
- Owed tellings: one clause in KERNEL.md §2.3 beside the dwell-law sentence (and the zh edition), and the lax-multi-scale-viability record.

## VERTICAL: A (reduced): the triangle-only core of vertical composition for path simulations; a block-start lower level under a path upper level (LaxSim.compPath); LaxSim.comp as its constant-path case

Modules: Becoming/MultiScaleViability.lean

### Frozen statements

```lean
All existing public statements stay byte-identical. Universe and implicit binders are those of the existing private `compOf` (MultiScaleViability:676): `{S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z} {Q₂ : Type u₂} {B₂ : Type v₂} {P R₁ R₂ π₁ π₂ M₁ M₂}`.

(A1) The core, public, placed before the vertical-composition section:
```lean
def PathLaxSim.compOf {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₂ : Nat → Nat} {M₂ : SlackDist Q₂}
    (sim₂ : PathLaxSim R₁ R₂ π₂ σ₂ M₂)
    (σ : Nat → Nat) (strict : Strict σ) (Epoch : Nat → S → Prop)
    (epoch_step : ∀ t s a s', Epoch t s → P.step s a s' → Epoch (t + 1) s')
    (start : ∀ k s, Epoch (σ k) s → sim₂.Epoch (σ₂ k) (π₁ s))
    (mid : Q₂ → Nat → Q₂) (Bl Ex ρ : Nat)
    (bound_block : ∀ k s s' w, Epoch (σ k) s → w.length = σ (k + 1) - σ k → Trace P s w s' →
      ∃ w₁ q₁', w₁.length = σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧
        M₂.d (π₂ (π₁ s')) (π₂ q₁') ≤ Bl)
    (bound_ex : ∀ k s u w, Epoch (σ k) s → w.length < σ (k + 1) - σ k → Trace P s w u →
      ∃ w₁ q₁', w₁.length < σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧
        (∀ q, M₂.d (sim₂.mid q w₁.length) (mid q w.length) ≤ ρ) ∧ M₂.d (π₂ (π₁ u)) (π₂ q₁') ≤ Ex) :
    PathLaxSim P R₂ (fun s => π₂ (π₁ s)) σ M₂
  -- strict := strict; Epoch := Epoch; EpochQ := sim₂.EpochQ; α := sim₂.α; β := sim₂.β;
  -- ε := sim₂.ε + Bl; η := sim₂.η + (Ex + ρ); mid := mid
```
It uses only `M₂.tri` and sim₂'s two fields.

(A2) A private split that also returns placement; `macro_excursion_split` keeps its statement and becomes its projection:
```lean
private theorem macro_excursion_place … (sim₁ : LaxSim P R₁ π₁ σ₁ M₁) (strict₂ : Strict σ₂)
    {k : Nat} {s u : S} {w₁ : List A} (epS : sim₁.Epoch (σ₁ (σ₂ k)) s)
    (w₁_lt : w₁.length < σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k)) (tr : Trace P s w₁ u) :
    ∃ (i : Nat) (s_i : S) (w_rem : List A) (w₁' : List B₁) (q₁' : Q₁),
      i < σ₂ (k + 1) - σ₂ k ∧ w₁'.length = i ∧ Trace R₁ (π₁ s) w₁' q₁' ∧
      σ₁ (σ₂ k + i) - σ₁ (σ₂ k) ≤ w₁.length ∧ w₁.length < σ₁ (σ₂ k + i + 1) - σ₁ (σ₂ k) ∧
      w_rem.length < σ₁ (σ₂ k + i + 1) - σ₁ (σ₂ k + i) ∧ Trace P s_i w_rem u ∧
      sim₁.Epoch (σ₁ (σ₂ k + i)) s_i ∧ sim₁.EpochQ (σ₂ k + i) q₁' ∧
      M₁.d (π₁ s_i) q₁' ≤ slack sim₁.α sim₁.ε i 0
```

(A3) After `LaxSim.comp`:
```lean
def LaxSim.compPath {σ₁ σ₂ : Nat → Nat}
    (sim₁ : LaxSim P R₁ π₁ σ₁ M₁) (sim₂ : PathLaxSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ j q₁, sim₁.EpochQ j q₁ → sim₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁)
    (mid : Q₂ → Nat → Q₂) (ρ : Nat)
    (place : ∀ k j i q, j < σ₂ (k + 1) - σ₂ k →
      σ₁ (σ₂ k + j) - σ₁ (σ₂ k) ≤ i → i < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) →
      M₂.d (sim₂.mid q j) (mid q i) ≤ ρ) :
    PathLaxSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ :=
  PathLaxSim.compOf sim₂ (fun k => σ₁ (σ₂ k)) (sim₁.strict.comp sim₂.strict) sim₁.Epoch sim₁.epoch_step
    (fun k s ep => epoch_compat (σ₂ k) (π₁ s) (sim₁.epoch_proj (σ₂ k) s ep)) mid
    (μ₂ Δ₁) (μ₂ (sim₁.β Δ₁ + sim₁.η)) ρ (…) (…)
  -- ε = sim₂.ε + μ₂ Δ₁ ;  η = sim₂.η + (μ₂ (sim₁.β Δ₁ + sim₁.η) + ρ)

theorem LaxSim.comp_toPath (sim₁ : LaxSim P R₁ π₁ σ₁ M₁) (sim₂ : LaxSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat) (μ₂) (μ₂_mono) (lip₂) (Δ₁) (absorb₁) :
    (LaxSim.comp sim₁ sim₂ epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁).toPath =
      LaxSim.compPath sim₁ sim₂.toPath epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁ (fun q _ => q) 0
        (fun _ _ _ q _ _ _ => Nat.le_of_eq (M₂.refl q)) := rfl
```

(A4) Bodies only: the private `compOf`'s `sim_block` and `excursion` fields become the `.sim_block` / `.excursion` of `PathLaxSim.compOf sim₂.toPath … (fun q _ => q) (μ₂ Δblock) (μ₂ Δex) 0 …`, with its bounds pushed through lip₂/μ₂_mono. Its data fields stay literally as written, so `LaxSim.comp` and `compAdditive` both run through the core. comp's bound_ex lambda calls macro_excursion_place or its projection.

Not built (dropped, see `dropped`): `PathLaxSim.comp` (lower path sim with drift), `PathLaxSim.advance_blocks`, any move of `LaxSim.advance_blocks`.
```

### Falsifier

Lean falsifiers:
- `comp_toPath` is not rfl (the `+ 0` on η, or proof-field mismatch). Then state it field by field (Epoch, EpochQ, α, β, ε, η, mid equalities by rfl) and say the join is field-wise.
- Rerouting compOf's proof fields breaks a downstream defeq: `LaxChain.chain_eps`'s `show`, `WitnessTwoScale.sim₁₂_params`' rfl, CausalAbstraction:989/991/1022/1025. Then keep compOf's old body; comp is a case only through comp_toPath, and the record says so.

What would count against the formulation: a wanted tower with a moving upper path and an irregular lower stride where no k-independent `mid` meets `place` within a useful ρ. That speaks for the block-indexed `mid` reformulation, kept open.

Wording falsifiers:
- Placement (within ρ; equality is ρ = 0) is a premise of this formulation, not of vertical path composition as such.
- Do not say "towers need paths" or present any block-start-versus-path contrast as a tower or stride obstruction. That gap is already `three_part_floor_le_of_stride_bound`, and the toy contrast was a symmetric-metric effect.
- Do not say CL2's kept-open item 5 is closed. Its first route (block-start lower level) is built; the second (lower path simulation) is not.
- `compAdditive` is a case of the core, not of compPath.

### Notes for the implementer

- About 170 lines.
- `comp`, `compOf`, `advance_blocks` and `macro_excursion_split` are declared inside `namespace LaxSim` (unqualified `def comp`, `private def compOf`). Declare `PathLaxSim.compOf` outside that namespace (before it opens, after `LaxSim.toPath` and the block-set section), or with `_root_`.
- Core excursion: `M₂.tri (π₂ (π₁ u)) (π₂ q₁') (mid q₂ w.length)`; then `M₂.tri (π₂ q₁') (sim₂.mid q₂ w₁.length) (mid q₂ w.length)` for the second summand; then add_assoc/add_comm rearrangement to `sim₂.β r + (sim₂.η + (Ex + ρ))`. Term mode; no simp or omega; empty axiom report.
- macro_excursion_place: move the tactic proof of macro_excursion_split; lift `hj_lt'` out of the `have h_rem_lt … := by` block (attack) and get the upper placement conjunct by `Naturals.le_sub_of_add_le`; `h_len_ge` is already in the proof.
- compPath's bound_ex: from macro_excursion_place get i, …; `place k i w.length q hi_lt lo hi` after rewriting `w₁'.length = i`; the M₂ bound is `lip₂` then `μ₂_mono` of `sim₁.excursion … Δ₁ …`.
- Cone: MultiScaleViability has 9 direct importers and, through OpenComposition, most of this line. This lane is affordable only because CL2's MultiScaleViability change is not on main and CL3 sits above CL2 on the same branch: one cone build in the train. In the lane, compile only MultiScaleViability, plus LaxChain and CausalAbstraction as the two defeq-sensitive importers if the queue allows, in an overlay with `lake +leanprover/lean4:v4.30.0-rc2`. Never bare lake; never in a linked worktree; check uptime and memory first. The cone build and the full suite are the train's, deferred.
- Run the statement-unchanged script: no existing statement may differ.
- Module docstring: one bullet for PathLaxSim.compOf and LaxSim.compPath.

## VERTICAL-2 (stage 2, sequential: after lanes VERTICAL and STRIDED are joined; appends to LaxCoarsening.lean): A-witness: a two-level tower whose upper level is a CL2 coarsening closes at stride 4 (non-vacuity of compPath with a moving upper path)

Modules: Becoming/LaxCoarsening.lean (new final section `PathTowerWitness`)

### Frozen statements

```lean
```lean
namespace PathTowerWitness
def P : Process Nat Unit := detProcess (· + 1)
def R₁ : Process Nat Unit := detProcess (· + 2)
def G (u : Nat) : Prop := 2 ≤ u
/-- stride 2: α = β = id, ε = 0, η = 1, epochs True -/
def lower : LaxSim P R₁ id (fun j => 2 * j) SlackDist.nat
/-- the identity at unit stride: α = β = id, ε = η = 0 -/
def unitUpper : LaxSim R₁ R₁ id id SlackDist.nat
def upper := unitUpper.coarsen (· + 2) (fun _ _ _ h => h) 1
def half : Nat → Nat | 0 => 0 | 1 => 0 | n + 2 => half n + 1
theorem place : ∀ k j i q, j < (1 + 1) * (k + 1) - (1 + 1) * k →
    2 * ((1 + 1) * k + j) - 2 * ((1 + 1) * k) ≤ i → i < 2 * ((1 + 1) * k + j + 1) - 2 * ((1 + 1) * k) →
    SlackDist.nat.d (upper.mid q j) (Viability.iterMap (· + 2) (half i) q) ≤ 0
def tower : PathLaxSim P (detProcess (Viability.iterMap (· + 2) (1 + 1))) (fun s => id (id s))
    (fun k => 2 * ((1 + 1) * k)) SlackDist.nat :=
  LaxSim.compPath lower upper (fun _ _ _ => trivial) id (fun h => h) (fun _ _ => Nat.le_refl _) 0
    (Nat.le_refl _) (fun q i => Viability.iterMap (· + 2) (half i) q) 0 place
theorem tower_certifies : tower.CertifiesAt G 3 0
end PathTowerWitness
```
No contrast clause, no `blockStartTower`, no `blockStartTower_fails`.

Radii checked by hand: tower.α 0 + tower.ε = 0; tower.β 0 + tower.η = peakIter (id · + 0) 1 0 + (0 + ((0 + 1) + 0)) = 1; margin with K = guardQ = (3 ≤ ·): mid q i ≥ q ≥ 3 and distNat u (mid q i) ≤ 1 give 2 ≤ u.
```

### Falsifier

Lean falsifiers:
- `place` cannot be met at ρ = 0 for this uniform lower stride (`half i = j` on 2j ≤ i < 2j + 2). Then the placement premise is too strong even in the uniform case and compPath's formulation must be reopened.
- `tower.β 0 + tower.η` does not reduce to 1.

Wording falsifiers:
- Say only: the first tower whose upper level is a coarsening, closing at stride 4 at Δ = 0.
- It does not show a tower is needed: a one-level `LaxSim.coarsen` at n = 3 closes the same guard.
- The guard is kept by the counter's monotonicity alone.

### Notes for the implementer

- About 70 lines.
- Build only after VERTICAL (compPath) and STRIDED (which owns LaxCoarsening in stage 1) are merged in the integration overlay.
- `place`: `coarsen_block_length 1 k` gives j < 2; `Nat.mul_add` and `Naturals.add_sub_cancel_left` give 2j ≤ i < 2(j+1); cases j ∈ {0, 1}; then `half i = j` on i < 4; conclude with `Nat.le_of_eq` of `distNat_self` after `congrArg`.
- lower/unitUpper proofs: `trace_detProcess_eq_iterMap` and `distNat_add_le`.
- No simp or omega; `decide` only on closed small terms; empty axiom report.
- Compile only LaxCoarsening against the joined MultiScaleViability. If the round is short on queue time this witness may slip to the next round without blocking the train; compPath would then land with comp_toPath as its only use, and the record must say so.

## Dropped

- **C as designed (SealedStrideTwoWitness: sealed_pair_stride_two_lax_kernel at 188/173, radius 12, the decide tables, the optional coarsened closed system)**: Not buildable as frozen in this round:
- Lane B changes coarsenPath's β and η, so C's numbers become false. Under B the sealed stride-2 radius at Δ = 11 is 11 and the floors are 189/174.
- `sealed_pair2_margin` is not a Lean statement (placeholder and holes).
- `sealed_pair2_drift` applies SlackDist.max to one argument.
- The proof plan for `sealedRootStep_det` has `partPath`'s arguments reversed.
- The headline kernel is dominated by the existing `sealed_pair_lax_kernel` on the same process and start (it would be equal after B), the precedent on which CL2's verdict dropped three_part_coarsened_lax_kernel.
- The join itself is nearly immediate: `hide` returns an OpenSubLaxSim and `OpenSubLaxSim.coarsenPath` takes any at σ = id; only three Prod.ext determinism lemmas were missing.
- It shares StridedLaxComposition with lane B and depends on B's results, so it cannot run in parallel.
Redesign on top of B is in kept_open.
- **A route 2: PathLaxSim.comp (lower path simulation, start₁, drift δ), PathLaxSim.advance_blocks, and moving LaxSim.advance_blocks**: - No instance with δ > 0 or with a lower simulation other than a toPath image.
- The lower path is spent as drift, a flatten-then-compose that closed_pathLaxSim's drift premise already does.
- compPath being "a case" of it is only an rfl unfolding.
- About 110 lines in the widest cone for a constructor whose use is not shown.
- Without it, PathLaxSim.advance_blocks is a second copy of an 8-line body with no caller.
Kept open as a lead.
- **A's contrast clause (path_tower_contrast's universal third clause, blockStartTower, blockStartTower_fails) and the suggested LaxSim.excursion_from_start**: The clause is true but is an effect of the symmetric metric distNat. With SlackDist.drop a block-start simulation at stride 4 closes the same guard (attack's counterexample, checked against the field shapes). The block-start-versus-path gap is already in Lean at a real instance (`three_part_floor_le_of_stride_bound`). A one-line general lemma with no user beyond the toy is not worth a declaration in MultiScaleViability's cone.
- **B's `close_coarsen_commute` name and the claim that three_part_stride_two_lax_kernel becomes a side of the commutation**: The statement is kept under the name `close_coarsen_absorb_iff`. The claim is dropped: that kernel is built on tripleSim2 (the compose of per-part coarsenings, macro listPortProcess of partMacro2, certificate tripleCert2), while the evaluated case is on tripleCoarse (coarsenPath of the composite, macro heldMacroOpen). No proof links the two. Only its radius becomes a call, of the general radius law.
- **B: retiring laxSim_trace_epoch in this round**: It is still uncalled (PolyComposition:3168), but no chosen lane edits PolyComposition. Deleting 7 lines would buy PolyComposition's whole import cone. It goes with the next PolyComposition edit, as CL2's note says.
- **D: re-deriving scheduledProcess_trace_block through the dwell law; making the old transfer theorems calls**: - The old transfers rest on weaker, policy-specific premises (ball_closed; a kernel under one schedule) that the dwell law cannot carry.
- Re-deriving the trace-block lemma would make CausalAbstraction import FamilyLaxViability and rebuild its importers for no compression.
- **E: the tellings "never needed", "pays only in radius", "settles both routes", and unit_absorb_forced as a case of unit_restart_defect**: - "Never needed" is built into the class: the path is pinned to the iterates and gains are free.
- The guard-facing radius does not change under transfer.
- The lax-class route is narrowed, not settled.
- unit_absorb_forced restarts from a wide macro value at distance r, not from the reading at 0.
The statements are kept; the wording is frozen in the item's falsifier.

## Kept open

1. **C redesigned on top of B (next round, same file as B).** With the slack inside the max, a sealed root at σ = id coarsened as one part is covered by B's general laws at every block length.
   - Build the three determinism laws (`sealedMacroProcess_det`, `pairPortProcess_det`, `closedMacroProcess_det`) and `sealedStep`.
   - Build a named path form of hide whose premises are on the inner parts (`OpenSubLaxSim.hideCoarsenPath`: detC, detH, time-free and step-closed epochs; macro `heldMacroOpen (sealedStep …) (n+1)`).
   - State the closing data as calls: for every n, the coarse sealed closing at drift 0 absorbs at Δ iff the unit one does (`coarsened_closing_absorb_iff` at the sealed root), with radius Δ (`coarsened_closing_of_unit`). The existing `sealed_pair_absorb_fails_at_ten` and `heavy_phase_absorb_fails` become its inputs.
   - Optionally the exact heavy threshold (fails at every Δ ≤ 77, absorbs at 78).
   - Word failures as failures of the absorption premise, not obstructions to the system. Any stride-2 kernel must say it is dominated by sealed_pair_lax_kernel.
   - Optional: a Prop-valued `DetTree sim stepA` mirroring SealTree with step-function indices, giving coarsenPath's premises at the root. This would be a real tree-wide path form, and it needs no choice.
   - Not built, argued only: a direct `hidePath` over path simulations needs a drift bound uniform over epoch macro states.

2. **Vertical composition, second route.** A lower path simulation under an upper one (start epoch at upper block starts plus a drift bound in the upper reading), with an instance at δ > 0 and closed_pathLaxSim's drift named as the same move. Also the block-indexed `mid : Nat → Q → Nat → Q` that removes placement, at the cost of changing the PathLaxSim structure; and a seeded restart that carries the lower macro.

3. **The domination law.** closePathStepGain and closePathBlockGain are monotone in the part's gain, β + η, drawMod and ε; `composeListPathSim` of coarsenings is dominated by `coarsenPath` of `composeListSim`. With it, tripleSim2's absorption (and so the parts-first 191 kernel) would be a case of `coarsened_closing_of_unit` and not a `decide`. Optional `peakIter_le_peakIter` for the radius comparison away from absorption.

4. **Close and coarsen beyond closing data.** Comparing the two routes' certificates (held inputs against the iterated closed step) off fixed points and at drift δ > 0, where only the forward half holds and the iff fails (δ = 120, Δ = 7, arithmetic outside Lean).

5. **The stride question in the lax class.** An iff for LaxSim closings needs a cross-restart bound on stepQ at fine readings. The stronger neededness question is also open: are there P, G, π, M and a coarse macro R such that no unit step whose (n+1)-th iterate is R (or agrees with it on the orbit) gives a unit LaxSim closing? Families with relational (non-deterministic) macro steps are not covered by the tube law. unit_absorb_forced as a call of `LaxSim.unit_step` is a later body change in FamilyLaxViability.

6. **The pooled or menu certificate over intervention-dependent macros.** `LaxCausalAbs.aligned_kernel` has no instance whose macros differ by intervention at stride ≥ 2; lcW's macro family is constant. An instance is owed. Whether on-grid starts are necessary in general is not claimed.

7. **Housekeeping.**
   - `laxSim_trace_epoch` (uncalled) with the next PolyComposition edit.
   - `ThreePartWitness.strict_id` / `stride_id_le_one` to the root namespace.
   - `coarsenIndex_succ` beside `coarsenIndex_eq` when MultiScaleViability is next reopened.
   - CL2's item E (a base structure for the repeated coarsenPath premise block), now repeated by four more theorems.
