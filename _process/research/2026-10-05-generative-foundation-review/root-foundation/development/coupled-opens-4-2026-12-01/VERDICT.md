# Row CL4: the design round's verdict

Five designers, five adversarial readers and a verdict on Fable, all reading the Lean only; nothing was built in this round. The full designs, attacks and verdict are in [design-round.json](design-round.json).

## Summary

Verdict for CL4's design round: build four lanes in three chains, keep D open with a better lead, and correct the tellings the attacks caught. Nothing was compiled or run; every statement was checked only by reading the Lean on the branch.\n\nRestart (A, StrideTube) is the round's main result. I checked its core against the definitions: a unit lax simulation onto a deterministic step restarts the reading tube from every reached state (unit_chain at q := π s, r := 0), so every restart defect is a radius the start margin must hold; both CL3 negatives become one call each. The CrossRestart iff is true in both directions as designed (necessity needs `live`; restartSim's fields check), and it is the unit, deterministic half of the iff KERNEL 2.3 lists as not proved. PhaseWitness checks by hand against SwitchedDrainWitness's guards (39 ≤ x, 40 ≤ c): stride two closes onto stepR at Δ = 0, η = 1; every unit step with square 41 at 40 fails; the floor macro 39 closes at unit stride, so neededness is relative to the held macro. The two body reroutes force the two laws to sit before restart_defect. 'Measures contraction' and 'what the stride buys' are struck.\n\nDomination (C, StridedLaxComposition) is built as designed: one law makes coarsened_closing_of_unit a case, replaces the coarse decides of the parts-first stride-2 and drift-1 closings by calls on stride-1 evaluations, and joins the tripleSim2 and tripleCoarse routes at one premise. The evaluation moves rather than vanishes, the witness shows equality, and strictness stays outside Lean.\n\nMenu (E, FamilyLaxViability) is built around LaxCausalAbs.restrict rather than a per-controller corollary, with the stride-2 three-mode witness: a common certificate {39, 40} keeps every block-aligned controller on the menu, while per-intervention certificates do not keep an on-grid controller over all three. The obstruction is macro-level and is not to be told as necessity or as an effect of stride or slack. The inside-block conjunct is dropped.\n\nSealed (B, StridedLaxComposition, after Domination) is built trimmed and is the first lane to cut: its general iff is coarsened_closing_absorb_iff read in the tree's bound, so its worth is the sealed and paired determinism laws, L0/L1, the backward half at every drift, and the sealed pair's 11/10 and heavy 77/78 figures at every block length.\n\nD's compDrift is dropped as the design recommends, but its three-way obstruction is not recorded as a closure: the attack's transport pivot is a sound fourth route (checked by hand) and is kept open as the lead for the next MultiScaleViability train.\n\nFiles read: StrideTube.lean, LaxCoarsening.lean, MultiScaleViability.lean, FamilyLaxViability.lean, StridedLaxComposition.lean, SealedLaxComposition.lean, CausalAbstraction.lean, Frame.lean, Viability.lean, Kernel/Enriched.lean under /Users/ren/theories/.claude/worktrees/full-review-20261129/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming.

## Lanes and build order

Three independent overlay chains; no lane edits PolyComposition, MultiScaleViability, LaxCoarsening, SealedLaxComposition or CausalAbstraction, and no existing statement changes anywhere.\n\nChain 1: Menu (FamilyLaxViability.lean). Chain 2: Restart (StrideTube.lean). Chain 3: Domination, then Sealed (both StridedLaxComposition.lean; Sealed is sequential after Domination in the same overlay because they edit the same file; Sealed uses only statements Domination leaves byte-identical).\n\nRestart and Menu touch disjoint files and can be written in parallel, each compiled against the unchanged other file; neither uses the other's new declarations (PhaseWitness and ModeMenuWitness are separate namespaces with selective opens of SwitchedDrainWitness). Because StrideTube imports FamilyLaxViability, the join compiles in the order FamilyLaxViability → StrideTube, and StridedLaxComposition independently, then the root Becoming.lean once. Rebuild cone at the join: FamilyLaxViability, StrideTube, StridedLaxComposition, root.\n\nPriority if the queue must cut: Restart and Domination first (the sharp answer and the Rule-4 join), then Menu, then Sealed. Within lanes, the cuttable parts are named in each spec (Restart's optional (a),(b); Domination's (9); Sealed's W3 with its fallback).\n\nPer the machine rule: each lane runs only its focused scratch compile and axiom reports; the join type-checks once and runs the union of focused checks; the full suite/gate is deferred to the end of the phase. Telling updates (module docstrings in-lane; KERNEL 2.3 and its zh edition with stamp, the two records, CL4 NOTE/VERDICT, places listing, verification registry via the core run) are owed at landing, after the Lean, in one pass.

## Restart: A: the restart law, the unit lax iff, and a held coarse macro that needs the stride (CL3 kept-open 5; KERNEL 2.3 'an iff for lax closings', unit half)

Modules: Becoming/StrideTube.lean

### Frozen statements

```lean
All in StrideTube.lean (importer: root only). No existing statement changes. Variables as in `section Tube` ({P : Process S A} {R : Process Q B} {π : S → Q} {M : SlackDist Q}).

PLACEMENT (binding): (1) and (2) go inside `section Tube` immediately BEFORE `LaxSim.UnitCertifiesAt.restart_defect` (line 426). (5)-(11) go in a new `section Restart` after `end Tube` and before `namespace SwitchedDrainWitness`. (12) is a new `namespace PhaseWitness` after `end SwitchedDrainWitness`.

(1) theorem LaxSim.restart_tube (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {s₀ : S} (epoch₀ : sim.Epoch 0 s₀)
    {Δ : Nat} (absorb : sim.α Δ + sim.ε ≤ Δ) :
    ∀ (w : List A) (s : S), Trace P s₀ w s → ReadingTube P π M stepQ s Δ

(2) theorem LaxSim.UnitCertifiesAt.restart_margin (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {G : S → Prop} {s₀ : S} {Δ : Nat}
    (h : sim.UnitCertifiesAt G s₀ Δ) {w v : List A} {s s' : S} (reach : Trace P s₀ w s)
    (tr : Trace P s v s') (u : S)
    (near : M.d (π u) (π s₀) ≤ M.d (π s') (Viability.iterMap stepQ v.length (π s))) : G u

(3) BODY ONLY, statement byte-identical: `LaxSim.UnitCertifiesAt.restart_defect` becomes one call of (1) at the one-letter course `[a]` (`.cons step (.nil s')`).

(4) BODY ONLY, statement byte-identical: `SwitchedDrainWitness.swap_unit_never_closes` becomes one call of (2) at w := [()], s := (39,1), v := [()], s' := (40,2), u := (38,0), closed by `Nat.lt_irrefl 38`. `stride_needed_for_swap_step` untouched.

(5) def CrossRestart (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (s₀ : S)
    (α : Nat → Nat) (ε : Nat) : Prop :=
  ∀ (w₁ w₂ : List A) (j : Nat) (u s s' : S) (a : A),
    Trace P s₀ w₁ u → Trace P s₀ w₂ s → w₂.length = w₁.length + j → P.step s a s' →
    M.d (π s') (stepQ (Viability.iterMap stepQ j (π u))) ≤
      α (M.d (π s) (Viability.iterMap stepQ j (π u))) + ε

(6) theorem traces_of_live {P : Process S A} {s₀ : S}
    (live : ∀ (w : List A) (s : S), Trace P s₀ w s → ∃ (a : A) (s' : S), P.step s a s') :
    ∀ (j : Nat) (w : List A) (u : S), Trace P s₀ w u → ∃ (v : List A) (z : S), v.length = j ∧ Trace P u v z   (may be private)

(7) theorem LaxSim.crossRestart (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {s₀ : S} (epoch₀ : sim.Epoch 0 s₀)
    (live : ∀ (w : List A) (s : S), Trace P s₀ w s → ∃ (a : A) (s' : S), P.step s a s') :
    CrossRestart P π M stepQ s₀ sim.α sim.ε

(8) theorem LaxSim.UnitCertifiesAt.orbitMargin (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {G : S → Prop} {s₀ : S} {Δ : Nat}
    (live : ∀ (w : List A) (s : S), Trace P s₀ w s → ∃ (a : A) (s' : S), P.step s a s')
    (h : sim.UnitCertifiesAt G s₀ Δ) : OrbitMargin π M stepQ G s₀ Δ

(9) def restartSim (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (s₀ : S)
    (α : Nat → Nat) (α_mono : ∀ {a b : Nat}, a ≤ b → α a ≤ α b) (ε : Nat)
    (cross : CrossRestart P π M stepQ s₀ α ε) : LaxSim P (detProcess stepQ) π id M
  with Epoch t s := ∃ w : List A, w.length = t ∧ Trace P s₀ w s; EpochQ t q := ∃ (w : List A) (j : Nat) (u : S), w.length + j = t ∧ Trace P s₀ w u ∧ q = Viability.iterMap stepQ j (π u); α := α; β := id; ε := ε; η := 0.
   theorem restartSim_certifiesAt (P) (π) (M) (stepQ) {s₀ : S} (α) (α_mono) (ε) (cross : CrossRestart P π M stepQ s₀ α ε) {G : S → Prop} {Δ : Nat} (absorb : α Δ + ε ≤ Δ) (margin : OrbitMargin π M stepQ G s₀ Δ) : (restartSim P π M stepQ s₀ α α_mono ε cross).UnitCertifiesAt G s₀ Δ

(10) theorem unitCertifiesAt_iff_crossRestart (P : Process S A) (π : S → Q) (M : SlackDist Q)
    (stepQ : Q → Q) (G : S → Prop) (s₀ : S)
    (live : ∀ (w : List A) (s : S), Trace P s₀ w s → ∃ (a : A) (s' : S), P.step s a s') :
    (∃ (sim : LaxSim P (detProcess stepQ) π id M) (Δ : Nat), sim.UnitCertifiesAt G s₀ Δ) ↔
      ∃ (α : Nat → Nat) (ε Δ : Nat), (∀ {a b : Nat}, a ≤ b → α a ≤ α b) ∧ α Δ + ε ≤ Δ ∧
        CrossRestart P π M stepQ s₀ α ε ∧ OrbitMargin π M stepQ G s₀ Δ

(11) def LaxSim.floorSim (P : Process S A) (π : S → Nat) (g : Nat) (s₀ : S)
    (kept : Viability.Kernel P (fun s => g ≤ π s) s₀) : LaxSim P (detProcess (fun _ : Nat => g)) π id SlackDist.drop   (Epoch _ s := Reach P s₀ s; EpochQ _ q := g ≤ q; α _ := 0; β := id; ε := 0; η := 0)
   theorem LaxSim.floor_unitCertifies (P : Process S A) (π : S → Nat) (g : Nat) {s₀ : S}
    (kept : Viability.Kernel P (fun s => g ≤ π s) s₀) {G : S → Prop} (margin : ∀ u, g ≤ π u → G u) :
    (LaxSim.floorSim P π g s₀ kept).UnitCertifiesAt G s₀ 0

(12) namespace PhaseWitness, `open SwitchedDrainWitness (M π₀ guardS guardQ floor odd s₀ σ₂ stride_two)` (guardS = 39 ≤ x, guardQ = 40 ≤ c, as read). Definitions exactly as in design A: kick, nextPh, next, P := Viability.disturbed next (fun _ => True), cyc, rootQ (40→39→41→42→40, identity elsewhere), stepR := Viability.iterMap rootQ 2, Kg c := c = 40 ∨ c = 41; lemmas cyc_trace, cyc_cases, cyc_floor, cyc_grid, grid_step, grid_excursion, kgcert : Viability.Certificate (detProcess stepR) guardQ Kg, kept : Viability.Kernel P (fun s => 39 ≤ π₀ s) s₀; def gridSim : LaxSim P (detProcess stepR) π₀ σ₂ M (Epoch t s := s = cyc t; EpochQ k q := q = (cyc (2 * k)).1; α := id; β := id; ε := 0; η := 1); theorem grid_certifies : LaxSim.Certifies (fun _ : Unit => gridSim) guardS s₀.
   theorem root_unit_never_closes {B₁ : Type z} (R₁ : Process Nat B₁) (stepQ : Nat → Nat)
    (det₁ : ∀ c b c', R₁.step c b c' → c' = stepQ c)
    (root : Viability.iterMap stepQ 2 (π₀ s₀) = stepR (π₀ s₀))
    (sim₁ : LaxSim P R₁ π₀ id M) (Δ : Nat) : ¬ sim₁.UnitCertifiesAt guardS s₀ Δ
   (one call of (2) at w := [(),(),()], s := (40,3), v := [(),()], s' := (39,1), u := (38,0)).
   theorem stride_needed_for_macro :
    LaxSim.Certifies (fun _ : Unit => gridSim) guardS s₀ ∧
    (∀ (Δ : Nat) (sim₁ : LaxSim P (detProcess rootQ) π₀ id M), ¬ sim₁.UnitCertifiesAt guardS s₀ Δ) ∧
    (LaxSim.floorSim P π₀ 39 s₀ kept).UnitCertifiesAt guardS s₀ 0
   (the design's rfl conjunct `∀ c, stepR c = iterMap rootQ 2 c` is dropped: it is the definition).

OPTIONAL, only if the lane has room, each independently droppable and reported as not built otherwise: (a) `PhaseWitness.root_iter_never_closes (stepQ : Nat → Nat) (root : Viability.iterMap stepQ 2 40 = 41) (n Δ : Nat) : ¬ IterCertifies P π₀ M stepQ n guardS s₀ Δ`; (b) a relational restart law through `LaxSim.advance_blocks` at σ = id (from a reached s, every course v to s' has an R-trace of length v.length from π s ending within Δ of π s') and the negative for every R₁ whose length-2 traces from 40 all end at 41. Neither is required for the item.
```

### Falsifier

Lean: (i) if `root_unit_never_closes` cannot be proved with only the start-agreement premise `root`, or someone exhibits a unit LaxSim onto a step with iterMap stepQ 2 40 = 41 that UnitCertifiesAt guardS s₀ Δ, the central claim is false. (ii) if `grid_certifies` fails, nothing shows neededness. (iii) if `restart_tube` needs more than epoch₀ and absorption, the law is narrower than stated. (iv) if `crossRestart`/`orbitMargin` need more than `live`, the iff's premise list is wrong; `live` must stay a visible premise, never silently dropped. (v) any non-empty axiom report (no omega, no simp, no core Nat lemma carrying propext; use Naturals.* / CoreHelpers.*). (vi) either body-only reroute changing a statement byte.

Wording falsifiers (reject in docstrings, KERNEL 2.3, records): 'a coarser stride is needed for this process' (false: floorSim closes at unit stride; neededness is relative to the held coarse macro value at the start); 'needed for every coarse macro'; 'the lax class / the cross-restart gain measures contraction' (false: from any witness (α, ε, Δ), α' x := max (α x + ε) (min x Δ), ε' := 0 is a witness with α' Δ = Δ; tell CrossRestart as a one-step invariance of the Δ-ball over cross pairs, same-time pairs of different reached states included, plus a monotone bound on growth from farther pairs); 'the phase witness isolates restarting at every phase' or 'this is what the stride buys' (the root's orbit already fails to follow the course time for time from s₀; say the witness does not separate the restart route from orbit tracking, and that swap does); 'restartSim is the least simulation' (say built); 'the second pair 39↔42 is forced' unless marked argued (the theorem needs agreement only at 40); 'the answer holds in the lax class' without 'deterministic unit macro steps' (relational unit macros stay open unless optional (b) is built); 'the iff for lax closings is proved' without 'unit stride, deterministic step, every reached state live'.

### Notes for the implementer

Checked by reading: UnitCertifiesAt is ⟨guardQ, K, cert, init, absorb, margin, epoch₀⟩ (LaxCoarsening:222); unit_chain is generic in t and returns EpochQ (t + w.length) and the iterMap bound; Kernel.Enriched.iterMap is `| 0, x => x | n+1, x => iterMap g n (g x)`, so iterMap g 1 x and iterMap g 2 x reduce by rfl; SlackDist.drop d x y = y - x; detProcess step : Process S Unit with step s _ t := t = step s; Kernel P guard s := ∀ t, Reach P s t → guard t. restart_tube: epoch at s is `sim.epoch_trace epoch₀ tr : sim.Epoch (0 + w.length) s`, macro epoch by `sim.epoch_proj`, r = 0 by `M.refl`, bound by `slack_eq_iterMap` + `slack_le_of_absorb sim.α_mono absorb _ 0 (Nat.zero_le Δ)`. For (10) with R = detProcess stepQ, det is `fun _ _ _ st => st`. restartSim needs a local single-letter-trace helper (FamilyLaxViability's `single_of_length` is private to that file); copy tubeSim's epoch_step. Hand-checked values: cycle (40,0)→(39,1)→(41,2)→(40,3)→(40,0); stepR 40 = 41, stepR 41 = 40; grid excursion drop 1; phase-3 restart defect 41 - 39 = 2; margin at (38,0). Follow the proof plans of design A. Budget 450-550 lines. Telling updates owed with the landing (not this lane's Lean): StrideTube module docstring (the sentence that an iff in the lax class stays open), KERNEL.md 2.3 last sentence and its zh edition with stamp, the lax-multi-scale-viability record, CL4 NOTE, places listing rerun. Machine rule for the implementer: compile only StrideTube (scratch build, pinned toolchain `lake +leanprover/lean4:v4.30.0-rc2`), check axiom reports of the new declarations; do not run the full suite or gate; check uptime before any build and never start a second copy of a live run; report which checks ran and that the full suite was deferred.

## Menu: E: a lax causal abstraction restricted to a menu, and a stride-2 instance with intervention-dependent macros (CL3 kept-open 6)

Modules: Becoming/FamilyLaxViability.lean

### Frozen statements

```lean
All in FamilyLaxViability.lean. No existing statement or body changes (sampled_kernel's body stays as it is). CausalAbstraction is NOT touched.

(1) In `section Aligned`, after `LaxCausalAbs.scheduled_kernel`:
def LaxCausalAbs.restrict {S : Type u} {A : Type v} {I : Type w} {Q : Type z} {B : Type x} {J : Type y}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {σ : Nat → Nat} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω σ M) {ι : Type u₁} (ν : ι → I) (o : ι) :
    LaxCausalAbs (⟨fun j => C₁.proc (ν j), o⟩ : CausalSystem S A ι)
      (⟨fun j => C₂.proc (ω (ν j)), o⟩ : CausalSystem Q B ι) π id σ M
  with obs_eq := rfl, strict/Epoch/EpochQ/epoch_proj/α/β/α_mono/β_mono/β_ge_id/ε/η := lc's, epoch_step j := lc.epoch_step (ν j), sim_block j := lc.sim_block (ν j), excursion j := lc.excursion (ν j).
No separate `menu_sampled_kernel` is frozen: a menu controller is `(lc.restrict ν o).sampled_kernel …` (and likewise scheduled_kernel and the older transfers). If the implementer finds the witness call unreadable without it, a one-line `LaxCausalAbs.menu_sampled_kernel` whose body is exactly that call may be added with the design's signature; it must not be proved by a second direct call of aligned_kernel.

(2) New `namespace ModeMenuWitness` after `end SwitchedDrainWitness`, `open SwitchedDrainWitness (odd next σ₂ M π₀ s₀ step_drop next_even next_odd cond_twice odd_two_mul odd_succ_of_even stride_two)`. Definitions exactly as design E: inductive Mode (drop | recover | leak); g (drop: if q<40 then q else q-1; recover: if q<40 then q+1 else q; leak: if q<40 then q-1 else q); dir; nextM; Cfine : CausalSystem (Nat × Nat) Unit Mode := ⟨fun i => Viability.disturbed (nextM i) (fun _ => True), .recover⟩; Cmac : CausalSystem Nat Unit Mode := ⟨fun i => Viability.disturbed (fun q _ => g i q) (fun _ => True), .recover⟩; menu : Bool → Mode (false ↦ drop, true ↦ recover); guardS s := 38 ≤ s.1; guardQ q := 39 ≤ q; K q := q = 39 ∨ q = 40; memberK; κL q := cond (Nat.beq q 40) .drop .leak. Lemmas g_step, g_shift, g_bound, le_block, nextM_even, nextM_block as designed.
  def lcM : LaxCausalAbs Cfine Cmac π₀ id σ₂ M  (Epoch t s := s.2 = t; EpochQ _ _ := True; α r := 2 * r; β := id; ε := 0; η := 1)
  theorem menu_cert : Viability.Certificate (pooledLaw (fun j => Cmac.proc (menu j))) guardQ K   (state it in whatever defeq form `(lcM.restrict menu false).sampled_kernel` elaborates against; the mathematical content is fixed)
  theorem member_cert (i : Mode) : Viability.Certificate (Cmac.proc i) guardQ (memberK i) ∧ memberK i (π₀ s₀)
  theorem floor (q x : Nat) (gq : guardQ q) (hd : q - x ≤ 1) : 38 ≤ x

(3) theorem menu_on_grid_kept :
    ∀ (σ' : Nat → Nat), (∀ j, ∃ k, σ' j = σ₂ k) → σ' 0 = 0 →
      ∀ {Q' : Type} (π' : Nat × Nat → Q') (κ : Q' → Bool) (j₀ : Bool),
        Viability.Kernel
          (sampledFeedbackProcess (⟨fun j => Cfine.proc (menu j), false⟩ : CausalSystem (Nat × Nat) Unit Bool) σ' π' κ)
          (fun st => guardS st.2.2) (σ' 0, j₀, s₀)
  proved as one call of `(lcM.restrict menu false).sampled_kernel menu_cert 0 (Nat.le_refl 0) (fun q u gq hd => floor q u.1 gq hd) rfl (Or.inr rfl) starts h0 π' κ j₀`.
  The design's second conjunct (κu sampling every clock reaches 37) is DROPPED from the frozen set; it may be added only as a separate theorem named `every_clock_leaves` with a docstring calling it a contrast that re-runs lcW's lesson.

(4) theorem members_not_menu :
    (∀ i, Viability.Kernel (Cfine.proc i) guardS s₀) ∧
    ¬ (∃ K' : Nat → Prop,
        Viability.Certificate (pooledLaw (fun i => Cmac.proc (id i))) guardQ K' ∧ K' (π₀ s₀)) ∧
    ¬ Viability.Kernel (sampledFeedbackProcess Cfine σ₂ π₀ κL) (fun st => guardS st.2.2)
        (σ₂ 0, κL (π₀ s₀), s₀)
```

### Falsifier

Lean: g_step fails at some y (then lcM.sim_block fails at α = 2r); menu_cert fails (hand values: drop 39 = 39, drop 40 = 39, recover 39 = 40, recover 40 = 40); the κL course on σ₂ does not reach 37 at clock 5 (hand: x = 40, 39, 39, 38, 38, 37; updates fire only at clocks 2 and 4; κL 39 = leak); some mode alone leaves 38 ≤ x from (40,0) (hand: drop visits {38,39,40}, recover {40,41}, leak {39,40}); `restrict` does not let `sampled_kernel` elaborate against `menu_cert` by defeq (then restate menu_cert in the unfolded form; if still failing, restrict is not the join it is told to be and the lane reports that); any non-empty axiom report.

Wording falsifiers: 'the pooled menu certificate is necessary' or 'is the right premise' (only: per-intervention certificates give neither aligned_kernel's premise nor its conclusion; KERNEL's 'Not yet proved: the necessity of any of these conditions' stays); 'carried across scales with lax slack at stride two' as the cause of the failure (the failure is macro-level: under κL the macro closed loop itself goes 40 →drop 39 →leak 38; it would occur at unit stride with an exact abstraction; near relatives already in Lean are CrossingContexts.pooled_crosses and SwitchedDrainWitness.pooled_leaves); any sentence that the instance shows aligned_kernel reaching where laxCausal_sampledFeedback_kernel_transfer cannot on the slice σ' = σ, π' = π, i₀ = κ (π s₀) (the reach is structural only: proper sub-grids, other readings, any first choice); 'off-grid switching with long blocks drains here' (not claimed); 'alignment is load-bearing on this instance' unless every_clock_leaves is built, and then only as 'sampling every clock leaves'.

### Notes for the implementer

Checked by reading: LaxCausalAbs fields (CausalAbstraction:116-140) take the intervention first in epoch_step/sim_block/excursion; sampled_kernel's certificate type is `pooledLaw (fun i => C₂.proc (ω i))`, which on the restricted system is `pooledLaw (fun i => (⟨fun j => C₂.proc (ω (ν j)), o⟩ : CausalSystem _ _ _).proc (id i))`, defeq to the menu's pooled law by projection reduction; sampledFeedbackProcess and its dwell step are stated for any CausalSystem. SwitchedDrainWitness's `pair_of_length`, `lt_two`, `trace_end` are private to this file, so the witness must stay in FamilyLaxViability. In g_bound use Naturals.sub_antitone (Prelude:905), Naturals.sub_le_of_le_add (Prelude:938), Naturals.le_dest; do NOT use core Nat.sub_le_sub_left (axiom report unverified in this repository). No omega, no simp; `decide` only on closed small terms. The 5-step course is `⟨⟨trivial, rfl⟩, rfl, rfl⟩` per step as in off_grid_leaves; if rfl on coarsenIndex is slow, state the update equalities as tiny decide lemmas. Budget 230-280 lines. Module docstring: replace the sentence 'No lax causal abstraction whose macros depend on the intervention and whose pooled macro has a certificate is exhibited here' by a bullet for ModeMenuWitness and one for restrict. Owed at landing: KERNEL 2.3 clause and zh edition, lax-multi-scale-viability record, CL4 NOTE (kept-open 6 answered), places rerun. This lane's file is imported by StrideTube: its focused compile is FamilyLaxViability alone; the join compiles StrideTube after it. Machine rule: focused scratch build with the pinned toolchain only, check uptime first, no full suite, report which checks ran and that the full suite was deferred.

## Domination: C: domination of per-part coarsenings by the coarsening formula, and closing data monotone along it (CL3 kept-open 3)

Modules: Becoming/StridedLaxComposition.lean

### Frozen statements

```lean
All in StridedLaxComposition.lean (importer: root only). No existing statement changes. Statements exactly as in design C (signatures there are frozen verbatim):

(1) structure OpenSubPathSim.CoarseLe (sim' : OpenSubPathSim C tol obs RA' πA' drawQA' σ' MA' MX πX EpochX EpochQX) (sim : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX) (n : Nat) : Prop with fields
  gain_le : ∀ r rX, sim'.gain r rX ≤ sim.gain (Viability.iterMap (fun r => sim.gain r rX + sim.ε) n r) rX
  ε_le : sim'.ε ≤ sim.ε
  excursion_le : ∀ r rX, sim'.β r rX + sim'.η ≤ CoreHelpers.natMax r (sim.gain r rX + sim.ε)
  drawMod_le : ∀ r, sim'.drawMod r ≤ sim.drawMod r
  (placed after OpenSubLaxSim.coarsenPath_absorb_slack).
(2) theorem OpenSubLaxSim.coarsenPath_coarseLe (simA) (stepA) (det) (epochX_free) (epochQX_free) (epochQ_free) (epochQ_step) (n : Nat) : OpenSubPathSim.CoarseLe (simA.coarsenPath stepA det epochX_free epochQX_free epochQ_free epochQ_step n) simA n
(3) theorem OpenSubPathSim.CoarseLe.compose (leA : simA'.CoarseLe simA n) (leB : simB'.CoarseLe simB n) : (simA'.compose simB').CoarseLe (simA.compose simB) n
(4) theorem composeListPathSim_coarseLe contract sim' sim n : ∀ (tail : List α) (head : α), (∀ i, i = head ∨ i ∈ tail → (sim' i).CoarseLe (sim i) n) → (composeListPathSim contract sim' head tail).CoarseLe (composeListSim contract sim head tail) n
(5) theorem coarsened_closing_of_coarseLe (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ) (detX) (freeQX) (stepQX) (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX) (n : Nat) (simC' : OpenSubPathSim C tol obs RC' πC' drawQ' (fun k => (n + 1) * k) MC' MX πX simX.EpochX simX.EpochQX) (le : simC'.CoarseLe simC n) (δ Δ : Nat)
    (absorb : CoreHelpers.natMax (simX.gain Δ (simC.drawMod (Δ + δ))) (simC.gain Δ (Δ + δ)) + CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n) simC' δ (n + 1) Δ + CoreHelpers.natMax simX.ε simC'.ε ≤ Δ ∧
      Viability.iterMap (closePathStepGain (simX.coarsenPath stepQ detX freeQX stepQX n) simC' δ) n Δ = Δ
  (placed immediately before coarsened_closing_of_unit, line 1179).
(6) BODY ONLY, statement byte-identical: `coarsened_closing_of_unit` := coarsened_closing_of_coarseLe simX stepQ detX freeQX stepQX simC n (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) (simC.coarsenPath_coarseLe stepA detC freeX freeQX freeQ stepQC n) δ Δ absorb.
(7) In StrideTwoWitness: theorem tripleSim2_coarseLe : OpenSubPathSim.CoarseLe tripleSim2 (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true) [(10, false), (10, false)]) 1.
(8) theorem triple2_closing : closePathBlockGain simX240x2 tripleSim2 0 2 7 + CoreHelpers.natMax simX240x2.ε tripleSim2.ε ≤ 7 ∧ Viability.iterMap (closePathStepGain simX240x2 tripleSim2 0) (2 - 1) 7 = 7 — one call of (5) on (7) and `triple_absorb_seven`. BODY ONLY: `triple2_absorb := triple2_closing.1`, `triple2_radius := triple2_closing.2` (statements byte-identical). `triple_absorb_seven` MOVES (statement and proof byte-identical) to before triple2_absorb (line 1572).
(9) theorem triple_absorb_seven_drift_one (the listSum/listMax form of design C at drawMod (7 + 1), gain 7 (7 + 1), ≤ 7, by `dsimp only […]; decide`) and theorem pair2_closing (same shape as (8) at drift 1); BODY ONLY: `pair2_absorb := pair2_closing.1`, `pair2_radius := pair2_closing.2`. If the decide of triple_absorb_seven_drift_one fails, drop (9) entirely, keep the two existing decides, and report it.
NOT built this round: the peak bound closePathStepGain_iterMap_le_peakIter_of_coarseLe (no user); the converse (parts-first coarse absorption gives the unit absorption under per-part gaps); the substrate-side generalization to any dominated SubstratePathSim. `triple2_absorb_fails_six` and `uniform_drift_absorb_fails` stay `decide`.
```

### Falsifier

Lean: (i) tripleSim2 is not definitionally composeListPathSim of partsSim's coarsenPath instances, so (7) needs hand modulus proofs beyond the refl fallback (then the witness was not built as its docstrings say). (ii) (5) at δ = 0, Δ = 7 on triple_absorb_seven does not reproduce triple2_absorb's statement by defeq (slack accounting bug). (iii) (6) fails because (coarsenPath).ε is not defeq simC.ε. (iv) any existing statement byte changes, or triple_absorb_seven's statement changes in the move. (v) non-empty axiom report.

Wording falsifiers: 'the 191 kernel no longer rests on an evaluation' / 'triple2_absorb is not a decide' without saying the evaluation moved to the one stride-1 evaluation triple_absorb_seven (shared with three_part_stride_one_seven and three_part_close_coarsen_seven); 'the domination is strict when the slacks are spread (gap ≥ 2)' as a sufficient condition (false: all gains 0, ε = 0 and 3 gives equal moduli; and g₁ = 2r, g₂ ≡ 1, ε = 0, n = 1, r = rX = 0 is strict with no gap); any claim of strictness as a Lean fact (it is outside Lean: gap 3, Δ = 4 example); 'the parts-first route does better on the three-part system' (it closes exactly where tripleCoarse does, at 7; all three parts share gain (r + rX + 2)/3 and ε = 1); any comparison of certificates or kernels (only moduli and closing data are compared; partMacro2 held inputs vs listPartStep held); 'composeListPathSim is not covered' left standing for the forward direction in the docstrings of coarsened_closed_absorb_unit and part_coarsened_closed_absorb_unit (it now holds only for the converse).

### Notes for the implementer

This lane goes FIRST in the StridedLaxComposition overlay chain; lane Sealed is sequential after it in the same overlay. Checked by reading: coarsened_closing_of_unit (1179) has exactly the frozen conclusion shape; three_part_close_coarsen_seven (2077) already feeds `triple_absorb_seven` to it at the same composeListSim, so the listSum/listMax form unifies with the unit premise at δ = 0; triple2_radius is stated at `(2 - 1)`; simX240x2 is simX240.coarsenPath at 1 by its type ascription. Proof of (5) is the present body of coarsened_closing_of_unit with three le-steps (drawMod_le with gain_mono; excursion_le for hstep; gain_le into the old sC chain) and the slack step natMax εX ε' ≤ natMax εX εC. Keep the anonymous-constructor fallback ⟨fun _ _ => Nat.le_refl _, Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩ ready for the member premise of (7). Lean order binds: triple2_closing and the moved triple_absorb_seven before three_part_stride_two_lax_kernel (1653); pair2_closing and triple_absorb_seven_drift_one before pair2_absorb (1737). Docstrings to bring to the round: module doc bullets (lines 64-110, incl. 'whose absorption stays a decide'), coarsened_closing_of_unit ('the case of coarsened_closing_of_coarseLe at the part's own coarsening'), coarsened_closed_absorb_unit, part_coarsened_closed_absorb_unit, triple2_absorb, triple2_radius, pair2_absorb, pair2_radius, three_part_stride_two_lax_kernel, three_part_close_coarsen_seven. Owed at landing: verification registry via the core run, places rerun, KERNEL 2.3 + zh stamp, CL3 VERDICT line on 'stays decide' and NOTE open list (domination closes; the converse is added as open). Budget about 200 lines. Machine rule: focused scratch build of StridedLaxComposition only with the pinned toolchain, check uptime first, no full suite, report which checks ran and that the full suite was deferred.

## Sealed: B (trimmed): a sealed level read in blocks — determinism of sealed and paired macros, the tree bound exact at unit stride, and the sealed pair's closing data at every block length and drift (CL3 kept-open 1)

Modules: Becoming/StridedLaxComposition.lean

### Frozen statements

```lean
All appended to StridedLaxComposition.lean, AFTER lane Domination in the same overlay chain. No existing statement or body changes; SealedLaxComposition and PolyComposition untouched. General part in a new section after close_coarsen_absorb_iff; witness in `namespace SealedStrideWitness` after `end StrideTwoWitness`.

(L0) theorem SealTree.gain_eq_at_unit {σ : Nat → Nat} {stride_le : ∀ k, σ (k + 1) - σ k ≤ 1} {…implicits as SealTree.gain_le…} {sim : OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX} {g : Nat → Nat → Nat} {inner : Nat → Nat → Prop} (h : SealTree 1 stride_le sim g inner) : ∀ Δ, sim.gain Δ Δ = g Δ Δ
(L1) theorem SealTree.inner_at_unit (same binders) (h : SealTree 1 stride_le sim g inner) : ∀ {Δ ρ : Nat}, Δ ≤ ρ → inner Δ ρ
(T1mp) theorem sealTree_coarsened_absorb_unit — binders exactly those of design B's `sealTree_coarsened_absorb_iff` (simX, stepQ, detX, freeQX, stepQX, simC at σ = id, hT : SealTree 1 stride_le simC g inner, stepA, detC, freeX, freeQ, stepQC) with `(n δ Δ : Nat)`, gapX, gapC, and
    (absorb : closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n) (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ (n + 1) Δ + CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    CoreHelpers.natMax (simX.gain Δ (simC.drawMod Δ)) (g Δ Δ) + CoreHelpers.natMax simX.ε simC.ε ≤ Δ
   (coarsened_closed_absorb_unit, then L0). Holds at EVERY drift δ.
(T2) theorem sealTree_coarsened_closing — exactly design B's statement (any Mstride, (n δ Δ ρ : Nat) (hρ : Δ + δ ≤ ρ) (hInner : inner Δ ρ) (absorb : natMax (simX.gain Δ (simC.drawMod ρ)) (g Δ ρ) + natMax simX.ε simC.ε ≤ Δ), conclusion: coarse block absorption at drift δ ∧ in-block radius Δ).
(T1) theorem sealTree_coarsened_absorb_iff — exactly design B's statement (δ = 0, gaps), proved from T1mp and from T2 at ρ = Δ with L1.
(D1) def sealedStep and theorem sealedMacroProcess_det — exactly design B's statements.
(D2) theorem pairPortProcess_det — exactly design B's statement.

Witness (namespace SealedStrideWitness): cellStep, sealedRootStep, sealedRoot_det, sealedRootSim (w : Nat), sealedRoot_epochStep (w : Nat), simX240Path (n), sealedRootPath (w n) — as design B.
(W1) theorem sealed_pair_coarse_closing (n : Nat) :
    (closePathBlockGain (simX240Path n) (sealedRootPath 2 n) 0 (n + 1) 11 + CoreHelpers.natMax simX240.ε (sealedRootSim 2).ε ≤ 11 ∧
      Viability.iterMap (closePathStepGain (simX240Path n) (sealedRootPath 2 n) 0) n 11 = 11) ∧
    ∀ δ : Nat, ¬ (closePathBlockGain (simX240Path n) (sealedRootPath 2 n) δ (n + 1) 10 + CoreHelpers.natMax simX240.ε (sealedRootSim 2).ε ≤ 10)
(W3) theorem heavy_phase_coarse_threshold (n : Nat) :
    (∀ δ Δ : Nat, Δ ≤ 77 → ¬ (closePathBlockGain (simX240Path n) (sealedRootPath 30 n) δ (n + 1) Δ + CoreHelpers.natMax simX240.ε (sealedRootSim 30).ε ≤ Δ)) ∧
    (closePathBlockGain (simX240Path n) (sealedRootPath 30 n) 0 (n + 1) 78 + CoreHelpers.natMax simX240.ε (sealedRootSim 30).ε ≤ 78 ∧
      Viability.iterMap (closePathStepGain (simX240Path n) (sealedRootPath 30 n) 0) n 78 = 78)
   FALLBACK if the 78-row decide table or the absorption at 78 is rejected: build instead
   theorem heavy_phase_coarse_absorb_fails (n : Nat) : ∀ δ Δ : Nat, Δ ≤ 17 → ¬ (closePathBlockGain (simX240Path n) (sealedRootPath 30 n) δ (n + 1) Δ + CoreHelpers.natMax simX240.ε (sealedRootSim 30).ε ≤ Δ)
   from heavy_phase_absorb_fails at ρ = Δ, and report that the docstring figure 78 in SealedLaxComposition stays 'from computation, not Lean'.
NOT built: hideCoarsenPath as a named def, DetTree, closedMacroProcess_det, any stride-(n+1) sealed kernel (dominated by sealed_pair_lax_kernel: same floors 189/174 from the same start), epoch-composition laws through hideEnv/compose (the root's epoch premises are proved at the instance by sealedRoot_epochStep).
```

### Falsifier

Lean: (i) L0's sealing case fails (iterMap _ (1 - 1) Δ not reducing to Δ, or hideEnv's gain not as read at SealedLaxComposition:603): then T1mp, T1 and every failure half fall, and only T2 and W1's absorbing half remain — report it, do not weaken silently. (ii) sealed_pair_absorb, sealed_pair_absorb_fails_at_ten or heavy_phase_absorb_fails (at ρ = Δ) are not accepted by defeq as the tree form at the instance. (iii) the gaps `Nat.le_refl 1` / `Nat.le_succ 1` are rejected (root ε is not 1 or simX240.ε not 0). (iv) the W3 table rejects some Δ < 78 or absorption at 78 (then the fallback, and the figure 78 is wrong or unproved). (v) non-empty axiom report; any existing statement byte changes.

Wording falsifiers: 'the stride does not matter for sealed systems'; telling T1/T1mp as a new invariance law (they are coarsened_closed_absorb_unit and coarsened_closing_absorb_iff read in the tree's bound: L0 says the tree bookkeeping is exact on the diagonal at unit stride and L1 that its inner conditions are automatic there); 'at δ > 0 only the forward half is proved' (false: the backward half T1mp holds at every δ with the gaps; what is missing at δ > 0 is an iff); calling the failures at 10 / ≤ 77 (or ≤ 17) obstructions to the system (they are failures of the absorption premise at every block length and drift; heavy_phase_leaves is the system fact); any claim or comparison of certificates or kernels at stride n + 1; 'the root's premises are discharged level by level' (only determinism composes by D1/D2; the epoch premises are proved by hand at the instance); 'T2 is general in the stride' as content (coarsenPath needs σ = id; say 'from the tree's absorption at any ρ ≥ Δ + δ'); 'HiddenDrawWitness / NestedCellsWitness are covered' (their absorb premises have the input form; their roots' det and epoch premises are not built); absorption above 78 claimed; hideCoarsenPath or DetTree called built.

### Notes for the implementer

This is the lane to cut first if the queue is tight: nothing else depends on it. Sequential after Domination in the same overlay (same file); it calls coarsened_closed_absorb_unit (1000, takes any δ — checked), coarsened_closing_of_unit and coarsened_closing_absorb_iff by statement, all unchanged by Domination. Checked by reading: SealTree is a Prop-valued inductive with leaf (g = sim.gain, inner True), pair (natMax of bounds, conjunction of inners), sealEnv; SealTree.gain_le : rY ≤ ρ → inner Δ ρ → sim.gain Δ rY ≤ g Δ ρ; sealed_pair_absorb (1625), sealed_pair_absorb_fails_at_ten (1638), heavy_phase_absorb_fails (1714, ∀ Δ ρ, Δ ≤ 17). Prove L0 by antisymmetry to avoid naming 40 binders: `≤` is `h.gain_le (Nat.le_refl Δ) (h.inner_at_unit (Nat.le_refl Δ))`; `≥` by induction using gain_mono and CoreHelpers.le_natMax_left in the sealing case (or the design's direct `show … ; rw [e, ih Δ]`). L1 by induction: leaf trivial, pair ⟨ihA, ihB⟩, sealing = IH plus `iterMap _ (1 - 1) Δ ≤ ρ` which is defeq Δ ≤ ρ. In sealedRoot_det pass every step function explicitly (no `_`: non-pattern higher-order unification). Put the tree `hT` in a `have` inside each witness proof, built as hide_closed_absorb builds it (`.pair (.seal … (.leaf (clusterSim w)) …) (.leaf _)`), and give `stride_le` explicitly where a leaf is built. W3 table follows the bounded-forall decide precedent of uniform_drift_absorb_fails; hand arithmetic from the attack: hidden term at 77 is 78 > 77, at 78 is 78 ≤ 78, outer term at 78 is 57. No simp, no omega. Budget about 300 lines. Owed at landing: one module-header bullet, KERNEL 2.3 + zh, coupled-laxity record, places rerun, registry via the core run. Machine rule: focused scratch build of StridedLaxComposition only with the pinned toolchain, check uptime first, no full suite, report which checks ran and that the full suite was deferred.

## Dropped

- **D route (i): PathLaxSim.compDrift (lower path spent as drift) with LaxSim.compPath_eq_compDrift, and PathLaxSim.advance_blocks in MultiScaleViability**: It is flatten-then-compose: compPath becomes its case only by an rfl unfolding at δ = 0, it loses the drift at its own instance (slack 1 where the tower's true slack is 0), it cannot take lower levels without epoch_proj, it has no caller, and it would rebuild MultiScaleViability's whole importer cone. The design itself recommends drop and the attack agrees on this route.
- **D routes (ii) block-indexed mid and (iii) seeded restart**: (ii) changes the PathLaxSim structure and every sim.mid statement in six modules with no consumer. (iii) needs a reverse-Lipschitz premise and has no instance; the design's 'restart defect reappears one level up' argument does not separate it from the restarted routes at identity-gain uppers (both need zero lower slack in the upper reading) and its gain formula was misstated (forward modulus on the block-end leg). Neither is recorded as an obstruction; (iii) stays only as an unbuilt lead.
- **A: 'the cross-restart gain measures contraction' and 'the phase witness names what the stride buys' as tellings; the rfl conjunct of stride_needed_for_macro**: The first is false (any witness can be replaced by one whose gain fixes Δ); the second overstates (every root already fails in the path class pinned to its iterates, so the witness does not isolate the restart route); the conjunct is the definition of stepR.
- **B: OpenSubLaxSim.hideCoarsenPath, DetTree, closedMacroProcess_det, a stride-(n+1) sealed kernel, W2 when W3 builds**: Uncalled declarations or dominated statements: T1mp/T2 cover every tree root, the kernel would repeat sealed_pair_lax_kernel's floors from the same start, and W3 contains W2.
- **C: closePathStepGain_iterMap_le_peakIter_of_coarseLe, a path ModLe with sim-against-sim monotonicity**: No user this round; the formula form of domination already carries kept-open 3's monotonicity inside coarsened_closing_of_coarseLe.
- **E: LaxCausalAbs.menu_sampled_kernel as a second direct call of aligned_kernel with a passive-index parameter, the optional sampled_kernel body change, and the inside-block conjunct of menu_on_grid_not_inside**: LaxCausalAbs.restrict is the minimal join (every LaxCausalAbs theorem then works on a menu), so a per-controller copy is redundant; the body change relies on structure eta for no gain; the κu conjunct re-runs lcW's lesson with the same zig exploit and says nothing about intervention-dependent macros.

## Kept open

1. Vertical composition of path simulations by path transport (from D's attack; not yet through its own design-and-attack round, so not frozen). Lead: pivot the composite excursion at the pushed lower path point π₂ (sim₁.mid q₁' i') instead of compOf's grid point π₂ q₁', with premises start₁ (lower macro epoch at the fine reading at upper block starts), epoch_compat, lip₂/μ₂, absorb₁ at Δ₁, and transport : ∀ k j i' q₁ q, j < σ₂ (k+1) - σ₂ k → i' < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k + j) → M₂.d (π₂ (sim₁.mid q₁ i')) (mid q (i' + (σ₁ (σ₂ k + j) - σ₁ (σ₂ k)))) ≤ M₂.d (π₂ q₁) (sim₂.mid q j) + ρ; composite ε = sim₂.ε + μ₂ Δ₁, η = sim₂.η + (μ₂ (sim₁.β Δ₁ + sim₁.η) + ρ) (compPath's data fields). I checked the excursion chain by hand and it is sound as argued; nothing is compiled. The right home is MultiScaleViability with compOf generalized to a pivot form so compOf, compPath and LaxSim.comp become cases with the private helpers generalized in place (no duplicated bodies); that waits for the next MultiScaleViability train. Open with it: lower levels without a restart (tubeSim, closed_pathLaxSim with a proper Kinv), and whether compTransport of two coarsenings closes exactly when the coarsening of the composite does at the product stride (the two-coarsened-identities instance at stride 4, CertifiesAt (3 ≤ ·) 3 0, is evidence, argued).\n2. Stride question, remaining: the stride-(n+1) lax iff with an excursion gain; the relational unit iff; relational unit macros in the negative (unless Restart's optional (b) is built); a contrast witness where a root closes in the path class at unit stride but not in the unit lax class for a held coarse macro; root_iter_never_closes if not built; necessity of `live` (a deadlocking counterexample is not exhibited).\n3. Domination, remaining: the converse (parts-first coarse absorption gives the unit absorption under per-part slack gaps ≤ 1; needs a member-extraction lemma for listMax, not found in what was read), which would make triple2_absorb_fails_six a call; strictness of domination as a Lean witness (outside Lean today: gap 3, Δ = 4); the substrate side generalized to any dominated SubstratePathSim; the peak bound below absorption.\n4. Sealed, remaining: epoch-composition laws through hideEnv and compose and with them the block-length transfer for HiddenDrawWitness and NestedCellsWitness at every depth; an iff at drift δ > 0; the header sentence of SealedLaxComposition about the threshold 78 (edit only on that module's next change).\n5. Causal menus, remaining: necessity of a pooled certificate (no converse proved; KERNEL's 'necessity of any of these conditions' stays open); off-grid schedules with long blocks on ModeMenuWitness; the argued sentence that with a macro constant in the intervention a member certificate is a pooled one (not stated in Lean); unit_absorb_forced as a call of unit_step (a later body change in FamilyLaxViability).\n6. laxSim_trace_epoch (PolyComposition, uncalled) still waits for the next PolyComposition edit.
