# Row CL5: the design round's verdict

Six designers and six adversarial readers on Opus; the verdict on Opus (the Fable limit was reached, resetting 4 December), all reading the Lean only; nothing was built in this round. The full designs, attacks and verdict are in [design-round.json](design-round.json).

## Summary

Build three leaf-module lanes; each rebuilds only its module and the root.

1. 'stride' (StrideTube) merges A and E.
   - They conflict over `live` and edit the same declarations. Checked against the Lean, E's prefix-split argument works at every strict σ: the restarted orbit is pushed block by block along the cross course itself, so no course from u is ever needed.
   - The lane builds one normal form at every strict σ. A lax closing exists exactly when there are monotone absorbing gains, a restart-closed block family (equivalently, membership in the Gfp of BlockRestartOp), and a margin of β Δ + η around the macro reach.
   - For deterministic macros, the forced family is the restarted orbits, so the condition becomes A's BlockCross. This gives laxCertifies_iff_blockCross at stride n+1 with no `live`, closing the open end KERNEL §2.3 names.
   - The unit iff is the σ = id case, and `live` is removed from it and from LaxSim.crossRestart.
   - restartSim retires; PhaseWitness.grid_restart names the rebuilt simulation; an optional LiveWitness proves `live` is still needed in orbitMargin for a partial macro.
2. 'converse' (StridedLaxComposition) merges C's converse with D's drift law.
   - CoarseGe.absorb_unit needs no Δ ≤ ρ, so one generic converse (any simC' dominated from below, any stride bound, any drift) covers three cases: the existing single-part theorem, D's drift law (the parts-first iff at every drift), and C's list converse and list iff.
   - triple2_absorb_fails_six becomes a call that holds at every drift, and three_part_routes_absorb_iff holds at every drift.
   - SlackGapWitness, with a concrete composite, shows domination is strict at the closing and that the gap bound of 1 is sharp.
3. 'held' (same file, after 'converse') builds the part-side HeldStep block (det, epochQ_free, epochQ_step) with laws through compose, drawShift, hideEnv and hideWith. With it:
   - the nest is read in blocks at every depth and every block length;
   - the sealed pair absorbs up to drift 8, where the tree bound reaches only drift 1;
   - the env and leak witnesses go by direct routes.

Not built:
- B is kept open. Its instance reaches nothing beyond coarsen∘comp, its transport premise is sufficient but not necessary, and it costs the 62-module cone.
- F1/F2 are deferred to the next PolyComposition rebuild. F3's rewire comes after HeldStep, with the re-cut bundle.
- E's unit-only forms are superseded by the every-σ form; BranchWitness stays open.

Every statement here was checked by reading the Lean at 918edf772f; nothing was built.

## Lanes and build order

Lanes and files:
- 'stride' touches only StrideTube.lean.
- 'converse' and 'held' touch only StridedLaxComposition.lean.

Order:
1. 'stride' and 'converse' run in parallel; their files are disjoint.
2. 'held' runs strictly after 'converse', in the same overlay chain: it edits the same file and calls coarsened_closing_absorb_iff_drift.
3. Then the integrator makes the prose and record edits (kept_open item 10). No lane touches root Becoming.lean, README, KERNEL.md or records.

Rebuild cone: each lane rebuilds its module plus the root. No change touches PolyComposition, MultiScaleViability, LaxCoarsening, FamilyLaxViability, OpenLaxComposition or SealedLaxComposition.

Checks:
- Each lane runs one focused compile with the pinned toolchain after checking load, memory, swap and disk, plus axiom reports.
- At the join, the union of the focused checks runs once.
- The full suite is deferred to the train.
- Readers do not run tests.

Within-lane order:
- stride: (1) the core chain, (2) and (3) the unit cases, (4) retirement, (6) grid_restart, (7) optionally LiveWitness.
- converse: A through D, then E, then F, then G (cuttable).
- held: the laws, then the sealed witnesses, then the nest, then env and leak (cuttable).

## stride: A+E merged: the lax iff at every strict stride as a normal form (restart-closed families, Gfp), with its deterministic closed form BlockCross. live is dropped everywhere; the unit iff is the sigma = id case.

Modules: Becoming/StrideTube.lean

### Frozen statements

```lean
WHY MERGED
A and E edit the same declarations (LaxSim.crossRestart, unitCertifiesAt_iff_crossRestart, restartSim) and disagree about `live`. A's necessity used traces_of_live from u; E showed live is not needed.

E's prefix argument holds at every strict sigma. A single trace_split of the cross course w2 at sigma(k+j) - sigma 0 gives a state reached at sigma(k+j) with a full block course after it. sim_block (or post-fixedness) then pushes the orbit one block. Checked against MultiScaleViability:201-280, FamilyLaxViability:196, LaxCoarsening:195-244 and StrideTube:519-722.

So the lane builds one relational normal form at every strict sigma: E's restart-closed family, generalized to blocks with A's excursion clause. A's BlockCross is its deterministic closed form, and the unit iff is its sigma = id case.

PLACEMENT
All in section Restart of StrideTube.lean.
(0) Move `private theorem single_step` (body byte-identical) to the top of section Restart.
(1) New subsection directly after `def CrossRestart`, before `traces_of_live`, in this order:

def BlockRestartOp (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) (X : Nat × Q → Prop) :
    Nat × Q → Prop :=
  fun p => ∀ (w : List A) (s : S), Trace P s₀ w s → σ 0 + w.length = σ p.1 →
    (∀ (v : List A) (s' : S), v.length = σ (p.1 + 1) - σ p.1 → Trace P s v s' →
      ∃ (b : B) (q' : Q), R.step p.2 b q' ∧ X (p.1 + 1, q') ∧
        M.d (π s') q' ≤ α (M.d (π s) p.2) + ε) ∧
    (∀ (v : List A) (u' : S), v.length < σ (p.1 + 1) - σ p.1 → Trace P s v u' →
      M.d (π u') p.2 ≤ β (M.d (π s) p.2) + η)

theorem blockRestartOp_mono (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) :
    Becoming.Kernel.Modal.MonotoneOp (BlockRestartOp P π M R σ s₀ α β ε η)

def BlockRestartClosed (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) (E : Nat × Q → Prop) : Prop :=
  (∀ (w : List A) (s : S) (k : Nat), Trace P s₀ w s → σ 0 + w.length = σ k → E (k, π s)) ∧
    Becoming.Kernel.Modal.PostFixed (BlockRestartOp P π M R σ s₀ α β ε η) E

def ReachMargin (π : S → Q) (M : SlackDist Q) (R : Process Q B) (G : S → Prop) (s₀ : S)
    (D : Nat) : Prop :=
  ∀ (q : Q) (u : S), Reach R (π s₀) q → M.d (π u) q ≤ D → G u

theorem LaxSim.blockRestartClosed {σ : Nat → Nat} (sim : LaxSim P R π σ M) {s₀ : S}
    (epoch₀ : sim.Epoch (σ 0) s₀) :
    BlockRestartClosed P π M R σ s₀ sim.α sim.β sim.ε sim.η (fun p => sim.EpochQ p.1 p.2)

theorem LaxSim.UnitCertifiesAt.reachMargin {sim : LaxSim P R π id M} {G : S → Prop} {s₀ : S}
    {Δ : Nat} (h : sim.UnitCertifiesAt G s₀ Δ) : ReachMargin π M R G s₀ Δ

def restartClosedSim (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    {σ : Nat → Nat} (strict : Strict σ) (s₀ : S) (α β : Nat → Nat)
    (α_mono : ∀ {a b : Nat}, a ≤ b → α a ≤ α b) (β_mono : ∀ {a b : Nat}, a ≤ b → β a ≤ β b)
    (β_ge_id : ∀ r, r ≤ β r) (ε η : Nat) (E : Nat × Q → Prop)
    (closed : BlockRestartClosed P π M R σ s₀ α β ε η E) : LaxSim P R π σ M
  -- Epoch t s := ∃ w : List A, σ 0 + w.length = t ∧ Trace P s₀ w s ; EpochQ k q := E (k, q);
  -- epoch_proj from closed.1; sim_block/excursion from closed.2 (k, q) epQ w s trw hw with α_mono/β_mono

theorem restartClosedSim_certifies (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    {σ : Nat → Nat} (strict : Strict σ) {s₀ : S} (α β : Nat → Nat)
    (α_mono : ∀ {a b : Nat}, a ≤ b → α a ≤ α b) (β_mono : ∀ {a b : Nat}, a ≤ b → β a ≤ β b)
    (β_ge_id : ∀ r, r ≤ β r) (ε η : Nat) (E : Nat × Q → Prop)
    (closed : BlockRestartClosed P π M R σ s₀ α β ε η E) {G : S → Prop} {Δ : Nat}
    (absorb : α Δ + ε ≤ Δ) (margin : ReachMargin π M R G s₀ (β Δ + η)) :
    LaxSim.Certifies (fun _ : Unit =>
      restartClosedSim P π M R strict s₀ α β α_mono β_mono β_ge_id ε η E closed) G s₀
  -- guardQ = K = Reach R (π s₀), closed by Reach.trans / Reach.of_step; start ⟨[], rfl, .nil s₀⟩

theorem laxCertifies_iff_blockRestartClosed (P : Process S A) (R : Process Q B) (π : S → Q)
    (M : SlackDist Q) {σ : Nat → Nat} (strict : Strict σ) (G : S → Prop) (s₀ : S) :
    (∃ sim : LaxSim P R π σ M, LaxSim.Certifies (fun _ : Unit => sim) G s₀) ↔
      ∃ (α β : Nat → Nat) (ε η Δ : Nat) (E : Nat × Q → Prop),
        (∀ {a b : Nat}, a ≤ b → α a ≤ α b) ∧ (∀ {a b : Nat}, a ≤ b → β a ≤ β b) ∧
        (∀ r, r ≤ β r) ∧ α Δ + ε ≤ Δ ∧
        BlockRestartClosed P π M R σ s₀ α β ε η E ∧ ReachMargin π M R G s₀ (β Δ + η)

theorem blockRestartClosed_gfp_iff (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) :
    (∃ E : Nat × Q → Prop, BlockRestartClosed P π M R σ s₀ α β ε η E) ↔
      BlockRestartClosed P π M R σ s₀ α β ε η
        (Becoming.Kernel.Modal.Gfp (BlockRestartOp P π M R σ s₀ α β ε η))

def BlockCross (P : Process S A) (π : S → Q) (M : SlackDist Q) (σ : Nat → Nat) (stepR : Q → Q)
    (s₀ : S) (α β : Nat → Nat) (ε η : Nat) : Prop :=
  ∀ (k j : Nat) (w₁ w₂ : List A) (u s : S),
    σ 0 + w₁.length = σ k → σ 0 + w₂.length = σ (k + j) →
    Trace P s₀ w₁ u → Trace P s₀ w₂ s →
    (∀ (w : List A) (s' : S), w.length = σ (k + j + 1) - σ (k + j) → Trace P s w s' →
      M.d (π s') (stepR (Viability.iterMap stepR j (π u))) ≤
        α (M.d (π s) (Viability.iterMap stepR j (π u))) + ε) ∧
    (∀ (w : List A) (u' : S), w.length < σ (k + j + 1) - σ (k + j) → Trace P s w u' →
      M.d (π u') (Viability.iterMap stepR j (π u)) ≤
        β (M.d (π s) (Viability.iterMap stepR j (π u))) + η)

theorem BlockRestartClosed.orbit {σ : Nat → Nat} (strict : Strict σ) {stepR : Q → Q}
    (det : ∀ q b q', R.step q b q' → q' = stepR q) {s₀ : S} {α β : Nat → Nat} {ε η : Nat}
    {E : Nat × Q → Prop} (hE : BlockRestartClosed P π M R σ s₀ α β ε η E)
    {k : Nat} {w₁ : List A} {u : S} (h₁ : σ 0 + w₁.length = σ k) (tr₁ : Trace P s₀ w₁ u) :
    ∀ (j : Nat) (w₂ : List A) (s : S), σ 0 + w₂.length = σ (k + j) → Trace P s₀ w₂ s →
      E (k + j, Viability.iterMap stepR j (π u))
  -- j = 0: hE.1 w₁ u k tr₁ h₁
  -- j+1: m := σ (k+j) - σ 0; one trace_split of w₂ at m; IH at the prefix;
  --      (hE.2 _ IH p₁ y trp₁ _).1 on the block p₂; det; Viability.iterMap_succ_apply
  -- No live is used, and no course from u.

theorem BlockRestartClosed.blockCross {σ : Nat → Nat} (strict : Strict σ) {stepR : Q → Q}
    (det : ∀ q b q', R.step q b q' → q' = stepR q) {s₀ : S} {α β : Nat → Nat} {ε η : Nat}
    {E : Nat × Q → Prop} (hE : BlockRestartClosed P π M R σ s₀ α β ε η E) :
    BlockCross P π M σ stepR s₀ α β ε η

def blockOrbits (P : Process S A) (π : S → Q) (σ : Nat → Nat) (stepR : Q → Q) (s₀ : S) :
    Nat × Q → Prop :=
  fun p => ∃ (k₁ j : Nat) (w : List A) (u : S), k₁ + j = p.1 ∧ σ 0 + w.length = σ k₁ ∧
    Trace P s₀ w u ∧ p.2 = Viability.iterMap stepR j (π u)

theorem BlockCross.blockRestartClosed {σ : Nat → Nat} {stepR : Q → Q} {s₀ : S}
    {α β : Nat → Nat} {ε η : Nat} (cross : BlockCross P π M σ stepR s₀ α β ε η) :
    BlockRestartClosed P π M (detProcess stepR) σ s₀ α β ε η (blockOrbits P π σ stepR s₀)

theorem blockCross_iff_blockRestartClosed (P : Process S A) (π : S → Q) (M : SlackDist Q)
    {σ : Nat → Nat} (strict : Strict σ) (stepR : Q → Q) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) :
    BlockCross P π M σ stepR s₀ α β ε η ↔
      ∃ E : Nat × Q → Prop, BlockRestartClosed P π M (detProcess stepR) σ s₀ α β ε η E

theorem reachMargin_detProcess_iff (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (G : S → Prop)
    (s₀ : S) (Δ : Nat) :
    ReachMargin π M (detProcess stepQ) G s₀ Δ ↔ OrbitMargin π M stepQ G s₀ Δ

theorem LaxSim.blockCross {σ : Nat → Nat} (sim : LaxSim P R π σ M) (stepR : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepR q) {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) :
    BlockCross P π M σ stepR s₀ sim.α sim.β sim.ε sim.η :=
  (sim.blockRestartClosed epoch₀).blockCross sim.strict det

theorem laxCertifies_iff_blockCross (P : Process S A) (π : S → Q) (M : SlackDist Q)
    {σ : Nat → Nat} (strict : Strict σ) (stepR : Q → Q) (G : S → Prop) (s₀ : S) :
    (∃ sim : LaxSim P (detProcess stepR) π σ M, LaxSim.Certifies (fun _ : Unit => sim) G s₀) ↔
      ∃ (α β : Nat → Nat) (ε η Δ : Nat),
        (∀ {a b : Nat}, a ≤ b → α a ≤ α b) ∧ (∀ {a b : Nat}, a ≤ b → β a ≤ β b) ∧
        (∀ r, r ≤ β r) ∧ α Δ + ε ≤ Δ ∧
        BlockCross P π M σ stepR s₀ α β ε η ∧ OrbitMargin π M stepR G s₀ (β Δ + η)
  -- composition of the three iffs above

theorem BlockCross.crossRestart_id {α β : Nat → Nat} {ε η : Nat} {stepQ : Q → Q} {s₀ : S}
    (h : BlockCross P π M id stepQ s₀ α β ε η) : CrossRestart P π M stepQ s₀ α ε

theorem CrossRestart.blockCross_id {α : Nat → Nat} {ε : Nat} {stepQ : Q → Q} {s₀ : S}
    (h : CrossRestart P π M stepQ s₀ α ε) : BlockCross P π M id stepQ s₀ α id ε 0

theorem unitCertifiesAt_iff_certifies (P : Process S A) (R : Process Q B) (π : S → Q)
    (M : SlackDist Q) (G : S → Prop) (s₀ : S) :
    (∃ (sim : LaxSim P R π id M) (Δ : Nat), sim.UnitCertifiesAt G s₀ Δ) ↔
      ∃ sim : LaxSim P R π id M, LaxSim.Certifies (fun _ : Unit => sim) G s₀
  -- mp via sim.unitTight (radius id Δ + 0 ≡ Δ); mpr via LaxSim.unitCertifiesAt_of_closing

(2) LaxSim.crossRestart: remove ONLY the `(live : …)` binder. New body: (sim.blockCross stepQ det epoch₀).crossRestart_id

(3) unitCertifiesAt_iff_crossRestart: remove ONLY the `(live : …)` binder.
- mp: ⟨sim.α, sim.ε, Δ, fun le => sim.α_mono le, absorb, sim.crossRestart stepQ (fun _ _ _ st => st) epoch₀, (reachMargin_detProcess_iff π M stepQ G s₀ Δ).mp h.reachMargin⟩
- mpr: (unitCertifiesAt_iff_certifies P (detProcess stepQ) π M G s₀).mpr ((laxCertifies_iff_blockCross P π M (σ := id) (fun k => Nat.lt_succ_self k) stepQ G s₀).mpr ⟨α, id, ε, 0, Δ, α_mono, fun h => h, fun r => Nat.le_refl r, absorb, cross.blockCross_id, margin⟩)

(4) Retire restartSim and restartSim_certifiesAt (full fold).

(5) LaxSim.UnitCertifiesAt.orbitMargin and traces_of_live: statements and bodies are unchanged. Update the docstring: the iff no longer calls it; it is the form for a partial deterministic macro, where live is needed.

(6) In PhaseWitness, after grid_certifies:
theorem grid_restart :
    ∃ c : BlockCross P π₀ M σ₂ stepR s₀ id id 0 1,
      OrbitMargin π₀ M stepR guardS s₀ 1 ∧
      LaxSim.Certifies (fun _ : Unit =>
        restartClosedSim P π₀ M (detProcess stepR) gridSim.strict s₀ id id (fun h => h) (fun h => h)
          (fun r => Nat.le_refl r) 0 1 (blockOrbits P π₀ σ₂ stepR s₀) c.blockRestartClosed) guardS s₀
  -- c := LaxSim.blockCross gridSim stepR (fun _ _ _ st => st) rfl (no live)

(7) OPTIONAL. Namespace LiveWitness, with P : Process Nat Unit having no steps:
theorem live_needed :
    (∀ q b q', P.step q b q' → q' = Nat.succ q) ∧
    (∃ sim : LaxSim P P id id SlackDist.nat, sim.UnitCertifiesAt (fun u => u = 0) 0 0) ∧
    ¬ OrbitMargin id SlackDist.nat Nat.succ (fun u => u = 0) 0 0
Use SlackDist.nat, not drop.

CASES MADE
- laxCertifies_iff_blockCross is the detProcess case.
- unitCertifiesAt_iff_crossRestart is the sigma = id case.
- E's unit relational iff is unitCertifiesAt_iff_certifies ∘ laxCertifies_iff_blockRestartClosed at id. Name it in the docstring; build no separate theorem.
- LaxSim.crossRestart is a one-line call.

Rebuild cone: StrideTube plus root.
```

### Falsifier

LEAN FALSIFIERS
(i) BlockRestartClosed.orbit needs a course from u, so the prefix split is not enough. Then keep live on the necessity and on both unit statements, and report. Hand check: s₀→a (dead), s₀→b→c→c, u = a, j = 1, s = c, via b.
(ii) restartClosedSim's fields do not close with time-exact epochs `σ 0 + w.length = t`.
(iii) unitCertifiesAt_iff_certifies.mp is rejected at `id Δ + 0`. A `show` is allowed; a statement change is not.
(iv) The new mpr of the unit iff does not elaborate. Fallback: keep restartSim, restartSim_certifiesAt and the old mpr byte-identical, retire nothing, and report.
(v) grid_restart fails: gridSim's α β ε η do not unfold to id id 0 1, or c.blockRestartClosed is rejected at σ₂.
(vi) LiveWitness's closing at 0 fails, or its OrbitMargin holds.
(vii) Any non-empty axiom report. Use only Naturals.* / Prelude arithmetic; never core Nat.add_sub_of_le or Nat.sub_add_cancel. Also any statement byte change beyond the two removed live binders.

WORDING FALSIFIERS (reject)
- "the relational iff is a closed criterion". It is a normal form: time-exact fine epochs, certificate = macro reach, macro epochs a restart-closed family = Gfp membership. Only determinism gives the closed form BlockCross.
- "live is never needed". It is needed in orbitMargin for a partial deterministic macro.
- "the iff measures contraction". The gains are free (argued).
- "closability is monotone in the stride".
- "the excursion clause is independent". This is argued only.
- "root_unit_never_closes / grid_certifies are cases". They are readings; grid_restart is the instance.
- "blockRestartClosed_gfp_iff is a new kernel law". It is coinduction at one operator.
- "ReachMargin is forced by the dynamics". It is forced by the certificate's full R-invariance in the closing's definition.
- "the guard-facing radius at stride > 1 is Δ". It is β Δ + η.

### Notes for the implementer

WHAT WE ARE DOING
We map 道理 / wisdom as minimal invariants in Lean 4 (v4.30.0-rc2): Init-only core, empty axiom reports. This lane answers CL4 kept-open item 2 (the lax iff at strides of two or more) and design E (is live needed; the relational iff). Both come out of one normal form at every strict schedule; the unit iff and the deterministic iff are its cases (Rule 4).

SETUP AND READING
- Use your own overlay or worktree, cloned with tools/machine/worktree.py. Never link .lake/packages.
- Read StrideTube.lean 440-805 and LaxCoarsening.lean 190-245 first.

LEAN DETAILS
- σ is not in the section's `variable` line; bind it explicitly.
- Write `Becoming.Kernel.Modal.*` in full.
- Eta-expand monotonicity arguments.
- In BlockCross.blockRestartClosed, destructure p as (k, q), then `subst` the two equations.

MACHINE RULE (Ren's)
- Before building, check uptime, memory_pressure, swap, df, and that Mathlib.olean is present.
- Run ONE focused compile of Becoming.StrideTube with `lake +leanprover/lean4:v4.30.0-rc2`, backgrounded and logged, plus axiom reports.
- No full suite or gate; that is deferred to the train.
- If something times out under load, rerun it alone before calling it a failure.
- Report which checks ran.
- Commit only your paths; prose and records belong to the integrator.

ORDER AND SIZE
- Order: (1) through (3), then (4), then (6), then (7) if there is room.
- Expect about +420 and -75 lines.

## converse: C+D core: one converse of domination at every drift (generic reflect form), the parts-first iff at every drift, the list converse and its strictness witness

Modules: Becoming/StridedLaxComposition.lean

### Frozen statements

```lean
WHY MERGED. C's per-part converse needs no Δ ≤ ρ: iterMap_absorb_slack at g := fun r => sim.gain r ρ + sim.ε gives sim.gain Δ ρ + E ≤ Δ at the same ρ. closePathBlockGain reads the gains at ρ = iterMap step (Mstride-1) Δ + δ ≥ Δ + δ (PolyComposition:2655). So one generic converse covers three things: the single-part theorem, D's drift law, and C's list converse. All of it lives in StridedLaxComposition.lean.

A. Helpers. Their docstrings name the CoreHelpers foldNatMax family and flag a merge at its next edit.
  theorem le_listMax_of_mem {α : Type} (proj : α → Nat) : ∀ (tail : List α) (head i : α), i = head ∨ i ∈ tail → proj i ≤ OpenComposition.listMax proj head tail
  theorem listMax_add_le_iff {α : Type} (proj : α → Nat) (c d : Nat) : ∀ (tail : List α) (head : α), OpenComposition.listMax proj head tail + c ≤ d ↔ ∀ i, i = head ∨ i ∈ tail → proj i + c ≤ d
  theorem listSum_le_listSum {α : Type} {f g : α → Nat} : ∀ (tail : List α) (head : α), (∀ i, i = head ∨ i ∈ tail → f i ≤ g i) → OpenComposition.listSum f head tail ≤ OpenComposition.listSum g head tail
  composeListPathSim_gain_eq_max / composeListPathSim_ε_eq_max / composeListPathSim_drawMod_eq_sum: exactly as in design C (home flagged: OpenLaxComposition).

B. Lower relation, placed after OpenSubPathSim.CoarseLe, binders copied from CoarseLe:
  structure OpenSubPathSim.CoarseGe (sim' : OpenSubPathSim C tol obs RA' πA' drawQA' σ' MA' MX πX EpochX EpochQX) (sim : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX) (n : Nat) : Prop where
    gain_ge : ∀ r rX, sim.gain (Viability.iterMap (fun r => sim.gain r rX + sim.ε) n r) rX ≤ sim'.gain r rX
    ε_ge : sim.ε ≤ sim'.ε
    drawMod_ge : ∀ r, sim.drawMod r ≤ sim'.drawMod r
  theorem OpenSubLaxSim.coarsenPath_coarseGe -- binders identical to coarsenPath_coarseLe; by reflexivity
  theorem OpenSubPathSim.CoarseGe.absorb_unit {…} {sim'} {sim} {n} (ge : sim'.CoarseGe sim n) {Δ ρ E : Nat} (lo : sim.ε ≤ E) (gap : E ≤ sim.ε + 1) (absorb : sim'.gain Δ ρ + E ≤ Δ) : sim.gain Δ ρ + E ≤ Δ

C. Generic converse, placed immediately before coarsened_closed_absorb_unit:
theorem coarsened_closed_absorb_unit_of_reflect {Ext Env QX BX S Obs Dist Int QC BC QC' BC' : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    {RC' : Process QC' (QX × BC')} {πC' : S → QC'} {drawQ' : QC' → Ext → Nat} {MC' : SlackDist QC'}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (n : Nat)
    (simC' : OpenSubPathSim C tol obs RC' πC' drawQ' (fun k => (n + 1) * k) MC' MX πX
      simX.EpochX simX.EpochQX)
    (Mstride δ Δ : Nat)
    (drawMod_ge : ∀ r, simC.drawMod r ≤ simC'.drawMod r)
    (reflect : ∀ ρ, simC'.gain Δ ρ + CoreHelpers.natMax simX.ε simC'.ε ≤ Δ →
      simC.gain Δ ρ + CoreHelpers.natMax simX.ε simC'.ε ≤ Δ)
    (gapX : CoreHelpers.natMax simX.ε simC'.ε ≤ simX.ε + 1)
    (absorb : closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n) simC' δ Mstride Δ +
        CoreHelpers.natMax simX.ε simC'.ε ≤ Δ) :
    CoreHelpers.natMax (simX.gain Δ (simC.drawMod (Δ + δ))) (simC.gain Δ (Δ + δ)) +
      CoreHelpers.natMax simX.ε simC'.ε ≤ Δ

D. Cases:
- theorem coarsened_closed_absorb_unit_drift: design D's statement verbatim. It is one call of the generic converse with:
  - simC' := simC.coarsenPath …
  - Mstride := n + 1
  - reflect := fun ρ h => (simC.coarsenPath_coarseGe … n).absorb_unit (CoreHelpers.le_natMax_right _ _) gapC h
- coarsened_closed_absorb_unit: BODY ONLY (statement byte-identical). The new body is the drift law lowered from Δ + δ to Δ.
- theorem coarsened_closing_absorb_iff_drift: design D's statement verbatim, := ⟨coarsened_closed_absorb_unit_drift …, fun h => (coarsened_closing_of_unit … n δ Δ h).1⟩.
- coarsened_closing_absorb_iff: BODY ONLY, optional, := the drift iff at 0. Fallback: keep the old body.

E. List converse and list iff:
theorem composeList_coarsened_closed_absorb_unit -- binders of design C with (Mstride δ Δ : Nat) in place of (δ Δ):
    (ge : ∀ i, i = head ∨ i ∈ tail → (sim' i).CoarseGe (sim i) n)
    (gapX : CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ simX.ε + 1)
    (gap : ∀ i, i = head ∨ i ∈ tail → CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ (sim i).ε + 1)
    (absorb : closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n) (composeListPathSim contract sim' head tail) δ Mstride Δ + CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ Δ) :
    CoreHelpers.natMax (simX.gain Δ (OpenComposition.listSum (fun i => (sim i).drawMod (Δ + δ)) head tail))
        (OpenComposition.listMax (fun i => (sim i).gain Δ (Δ + δ)) head tail) +
      CoreHelpers.natMax simX.ε (OpenComposition.listMax (fun i => (sim i).ε) head tail) ≤ Δ
  -- one call of C at composeListSim / composeListPathSim
theorem composeList_coarsened_closing_absorb_iff -- same binders without Mstride, plus (le : …CoarseLe…) (ge : …CoarseGe…) (δ Δ : Nat) gapX gap :
    closePathBlockGain (simX.coarsenPath … n) (composeListPathSim contract sim' head tail) δ (n + 1) Δ + CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ Δ ↔ [E's conclusion form]

F. Witness joins in StrideTwoWitness:
- MOVE triple_absorb_fails_six (statement and proof byte-identical) to just before triple2_absorb_fails_six.
- theorem triple2_absorb_fails_below_seven : ∀ δ Δ, Δ < 7 → Δ < closePathBlockGain simX240x2 tripleSim2 δ 2 Δ + CoreHelpers.natMax simX240x2.ε tripleSim2.ε
  -- proof: E at Mstride 2, then triple_absorb_fails_six Δ (Δ + δ) (Nat.le_add_right Δ δ) …
- triple2_absorb_fails_six: BODY ONLY := triple2_absorb_fails_below_seven 0. Fallback: keep `decide`.
- theorem three_part_routes_absorb_iff (δ Δ : Nat) : closePathBlockGain simX240x2 tripleSim2 δ 2 Δ + CoreHelpers.natMax simX240x2.ε tripleSim2.ε ≤ Δ ↔ closePathBlockGain simX240x2 tripleCoarse δ 2 Δ + CoreHelpers.natMax simX240.ε (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true) [(10, false), (10, false)]).ε ≤ Δ

G. Strictness:
- def OpenSubLaxSim.raise (sim) (g) (g_mono) (g_ge : ∀ r rX, sim.gain r rX ≤ g r rX) (e) (e_ge : sim.ε ≤ e) : same type as sim. Only gain and ε change. SubstrateLaxSim.raise is analogous.
- namespace SlackGapWitness, after `end StrideTwoWitness`, with defs simXslack2, gapGain, gapEps, gapPartSim, gapPartPath, simXslack2x2, gapPairPath, gapPairStep, gapPair_det, gapPair_epochStep, gapCoarse. The names avoid clashing with the premise name gapX.
- theorem parts_first_strict_at_gap_two: design C's six conjuncts with the renamed defs; by decide.
- theorem composite_first_fails_at_ten : ¬ (closePathBlockGain simXslack2x2 gapCoarse 0 2 10 + CoreHelpers.natMax simXslack2.ε (composeListSim (partsContract 99 (by decide)) gapPartSim (10, false) [(10, true)]).ε ≤ 10). It uses concrete data, not a ∀ over hypothetical data.

No existing statement changes. PolyComposition, MultiScaleViability, OpenLaxComposition and OpenComposition are untouched.
```

### Falsifier

LEAN FALSIFIERS
(i) CoarseGe.absorb_unit does not close without Δ ≤ ρ. In that case, report it and fall back to D's separate hΔδ argument.
(ii) The composeListSim/composeListPathSim pair does not share C, tol and obs. Then the list converse gets its own body, and the claim that the theorem is now one call is withdrawn.
(iii) coarsened_closed_absorb_unit's new body does not elaborate (coarsenPath's ε should be simA.ε by defeq). Keep the old body.
(iv) triple2_absorb_fails_below_seven does not elaborate. Watch three points: sigma2 against fun k => (1+1)*k; the member gap by defeq ((partsSim 99 _ i).ε ≡ 1); and 2 against 1+1. Then keep `decide` and withdraw the 'every drift' claim.
(v) decide contradicts the hand values of SlackGapWitness: parts-first 7+3 = 10 ≤ 10; unit 11 > 10; gaps 3 ≤ 3 and 3 ≤ 4, with the (10,false) gap exactly 2; formula 9 > 7. Then strike the strictness claim.
(vi) three_part_routes_absorb_iff fails at some δ.
(vii) Any non-empty axiom report, or any byte change to an existing statement.

WORDING FALSIFIERS (reject these sentences)
- "parts-first never closes earlier" without the per-part gap ≤ 1 premise.
- "strictness of the three-part dynamics". The strictness is of the closing condition computed from declared, raised moduli.
- "strict whenever slacks spread", or "different maximizers imply strictness". This is a reading of one witness.
- "the decide vanished", or "already shared". The decide became a call on triple_absorb_fails_six, which has its first caller here.
- "closed-first iff at δ > 0". It stays open; the δ = 120 remark stands.
- Any comparison of certificates or kernels. Only absorption and closing data are compared.

### Notes for the implementer

WHAT WE ARE DOING
We map 道理 / wisdom in Lean 4, Init-only, with empty axiom reports. This lane closes two open points:
- CL4 kept-open item 3: the converse and strictness of domination.
- The open gap 'At δ > 0 no iff is proved' for parts-first closings.
Both are closed by ONE generic converse; its cases are the existing single-part theorem, the drift law and the list converse (Rule 4).

READ FIRST
- StridedLaxComposition.lean: 1000-1250, 1360-1600, 1840-2130 and 2420-2630.
- PolyComposition: 2600-2670.

ARITHMETIC
- Use only Naturals.* and CoreHelpers.*.
- Use Eq.subst with explicit motives where `rw` cannot see 2 against 1+1.
- The decide tables may need `set_option maxRecDepth`.

MACHINE RULE (Ren's)
- Check load, memory, swap and disk first.
- Run ONE focused compile of Becoming.StridedLaxComposition with `lake +leanprover/lean4:v4.30.0-rc2`, backgrounded and logged, plus axiom reports.
- No full suite; it is deferred.
- Rerun load timeouts alone before calling them failures.
- Commit only your own paths.

CUT ORDER (keep A-F)
1. composite_first_fails_at_ten
2. SlackGapWitness and the raise defs
3. three_part_routes_absorb_iff
4. the optional iff body

The 'held' lane edits this file after you land.

## held: D rest: the part-side held-step block composes constructor by constructor; every sealed witness read in blocks at every block length, the sealed pair at every drift

Modules: Becoming/StridedLaxComposition.lean

### Frozen statements

```lean
SEQUENTIAL after lane 'converse', in the same file (StridedLaxComposition.lean) and the same overlay chain. It uses coarsened_closing_absorb_iff_drift.

A. Place after pairPortProcess_det, before namespace StrideTwoWitness.
structure OpenSubLaxSim.HeldStep {S Obs Dist Int Ext QX QA BA : Type} {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)} {πA : S → QA} {drawQA : QA → Ext → Nat} {σ : Nat → Nat} {MA : SlackDist QA} {MX : SlackDist QX} {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (simA : OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX) (stepA : QA → QX → QA) : Prop where
  det : ∀ q qX b q', RA.step q (qX, b) q' → q' = stepA q qX
  epochQ_free : ∀ k k' q, simA.EpochQ k q → simA.EpochQ k' q
  epochQ_step : ∀ k q qX, simA.EpochQ k q → simA.EpochQ k (stepA q qX)
structure SubstrateLaxSim.HeldStep {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat} {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX) (stepQ : QX → (Ext → Nat) → QX) : Prop where
  det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h
  epochQX_free : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q
  epochQ_step : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h)
def pairPortStep {QX QA QB : Type} (stepA : QA → QX → QA) (stepB : QB → QX → QB) (q : QA × QB) (qX : QX) : QA × QB := (stepA q.1 qX, stepB q.2 qX)
theorem OpenSubLaxSim.HeldStep.compose        -- design D's statement verbatim
theorem SubstrateLaxSim.HeldStep.drawShift    -- design D's statement verbatim
theorem OpenSubLaxSim.HeldStep.hideEnv        -- design D's statement verbatim (hC : simC.HeldStep stepC) (hH : simH.HeldStep stepH) : (hideEnv …).HeldStep (sealedStep stepC stepH drawQC)
theorem OpenSubLaxSim.HeldStep.hideWith       -- design D's statement verbatim; proof term through hideEnv at drawShift 0
HeldStep.hide is not built. Use hideWith with drawModHide := simC.drawMod (hide by delta; `show` if needed).

B. In SealedStrideWitness:
- Theorems simX240Held, cellHeld, partHeld, sealedRootHeld: design D's statements.
- sealedRoot_epochStep: BODY ONLY := (sealedRootHeld w).epochQ_step.
- theorem sealed_pair_drift_closing (n : Nat): design D's three conjuncts verbatim (absorbs at 11 for δ ≤ 8; fails at δ = 9; the tree premise fails for ρ ≥ 13).
  - Conjuncts (i) and (ii) go via coarsened_closing_absorb_iff_drift with sealedRoot_det and sealedRoot_epochStep 2.
  - For (iii), add the private lemma sealedPair_tree_premise_form, proved by Iff.rfl, identifying the explicit form with sealTree_coarsened_closing's premise for the sealed pair's tree at (11, ρ).
- theorem env_pair_coarse_closing (n : Nat): design D's statement, with envRootSim, envRootHeld and envRootPath as in D.

C. New namespace NestedStrideWitness:
  def nestStep (m : Nat) {F : Type} (QYF : Type) (parQ : QYF → Nat) : NestQ m → QYF × Nat → NestQ m :=
    match m with
    | 0 => fun (u : Nat) qYH => (u + CoreHelpers.natMin 240 (parQ qYH.1)) / 3
    | m + 1 => pairPortStep (sealedStep (nestStep m (F := Sum F Unit) (QYF × Nat) Prod.snd) (fun (y : Nat) (h : Unit → Nat) => subStep240 (fun _ => y) h ()) (nestDrawQ m (F := Sum F Unit) nestInnerPar)) (fun (u : Nat) (qYH : QYF × Nat) => (u + CoreHelpers.natMin 240 (parQ qYH.1)) / 3)
  nestCellHeld; nestHeld (a : Bool) (m : Nat) : ∀ {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF), (nestSim a m parF isPar O).HeldStep (nestStep m (F := F) O.QYF O.parQ)
  nestTopStep, nestTopHeld, nestTopPath, nest_coarse_closing (d n : Nat)   -- design D's statements verbatim
  theorem leak_coarse_absorb_fails (n : Nat) : ∀ δ Δ : Nat, Δ ≤ 51 → ¬ (closePathBlockGain (simX240Path n) (nestTopPath true 4 n) δ (n + 1) Δ + CoreHelpers.natMax simX240.ε (nestTopSim true 4).ε ≤ Δ)
  Prove it by the direct route: coarsened_closed_absorb_unit(_drift) plus leak_absorb_fails at the root's own gain. No SealTree.

whole_coarse_absorb_fails is not built.

No existing statement changes. coarsenPath keeps its loose premises this round; call sites pass the h.* fields.
```

### Falsifier

Lean falsifiers:
(i) nestStep does not elaborate in `match m with` form, or nestHeld's step is not one call of compose ∘ hideWith. Then report that the laws do not carry depth by calls.
(ii) HeldStep.hideEnv needs a premise beyond hC and hH. That would mean the part-side cut is wrong.
(iii) hideWith by proof term is rejected. Then use explicit field proofs; no statement change.
(iv) In sealed_pair_drift_closing, decide rejects a row with δ ≤ 8, accepts δ = 9, or rejects the ρ ≥ 13 failure; or sealedPair_tree_premise_form is not Iff.rfl. Then the claim that the tree bound is strictly weaker off the diagonal is struck or restated.
(v) env_pair_absorb, env_pair_absorb_fails or nest_absorb is not accepted by defeq in the tree forms.
(vi) Any non-empty axiom report or statement byte change.

Wording falsifiers (reject):
- 'coarsenable' from HeldStep alone. Say 'meets the part-side held-step block'. The outer substrate's epochX_free and epochQX_free stay separate premises.
- 'sealing removes time-freedom'. Sealing removes only the need for a time-free hidden fine epoch.
- 'a tree-level held-step law'. There is none: SealTree is a Prop and steps are data.
- 'the sealed drift iff is in the tree's bound'. It is in the root's own gain.
- Calling the witnesses kernels or system facts. They are absorption and closing data; no kernel at block length n+1 is built.

### Notes for the implementer

WHAT WE ARE DOING
We map 道理 / wisdom in Lean 4 with empty axiom reports. This lane gives the coarsening premises a composing object, with one law per constructor. A later F3 rewire of coarsenPath will take that object. The lane also reads every sealed witness in blocks at every block length, and the nest at every depth.

BEFORE YOU START
- Start only after 'converse' is merged in the overlay chain.
- Read StridedLaxComposition 1650-1840 and 2690-2833.
- Read SealedLaxComposition 150-260 and 540-640, plus the HiddenDrawWitness and NestedCellsWitness namespaces.

CONSTRUCTION NOTE
nestStep must use parameters plus `match m with`. Equation-style patterns bind the implicit F wrongly, as the attack on D showed.

MACHINE RULE (Ren's)
- Check load, memory, swap and disk first.
- Run ONE focused compile of Becoming.StridedLaxComposition with `lake +leanprover/lean4:v4.30.0-rc2`, backgrounded and logged, plus axiom reports.
- No full suite; it is deferred to the train.
- Rerun load timeouts alone before calling them failures.
- Commit only your own paths.

CUT ORDER
1. env_pair_coarse_closing
2. leak_coarse_absorb_fails
3. the sealedRoot_epochStep body
4. conjunct (iii)
Keep the HeldStep laws, nestHeld and nest_coarse_closing.

## Dropped

- **B: vertical composition with a lower path simulation (compPivot / compTransport), this round**: Kept open; not built this round. Three reasons:
- Its only instance shows no new reach. It is LaxSim.coarsen of the unit composite at n = 3, and coarsenings under coarsenings are already reachable by coarsen∘comp.
- The transport premise is sufficient but not necessary. The expansive 2x/4x counterexample has a composite, yet transport fails for every ρ.
- It costs a rebuild of the 62-module MultiScaleViability cone.

Build it on the next MultiScaleViability/PolyComposition train, together with F1/F2 and VERDICT item 6, and only with a new-reach witness: a non-coarsening middle level (a compPath output with a moving path, start₁ holding) that closes where coarsen∘comp does not. The form to build: compBound (p-free) and compTransport; compPath as an rfl case; the contrast stated over all compPath parameters.
- **F1/F2: retire laxSim_trace_epoch; move strict_id / stride_id_le_one to PolyComposition's root**: This is correct and nearly free, but only when PolyComposition rebuilds anyway (a cone of 13 modules). No PolyComposition change was chosen this round, so it is deferred to the next train that edits PolyComposition.
- **F3: one bundle per side, rewiring coarsenPath and its 15 theorems**: The designed five-field part bundle is the wrong cut. The attack's counterexample (an outer EpochY that reads time) breaks the hideEnv law for it. The right cut (det, epochQ_free, epochQ_step) is built in lane 'held' as HeldStep. Rewiring coarsenPath and its theorems onto it is a separate mechanical lane after 'held', with a field-diff table.
- **E: unit-only RestartClosed / relSim / unitCertifiesAt_iff_restartClosed**: Superseded by the every-σ normal form in lane 'stride'. The unit case is unitCertifiesAt_iff_certifies composed with laxCertifies_iff_blockRestartClosed at id (Rule 4: said once).
- **E: AllTraceRestart and BranchWitness.choice_needed**: Kept open as a cheap follow-up. It only refutes one candidate closed form, and it would now have to be restated at general σ.
- **A: trace_det_iterMap, live-using LaxSim.blockCross, blockRestartSim, option-1 mixed route**: Superseded by the live-free orbit lemma on families and by restartClosedSim at blockOrbits. The full fold is taken, with a stated fallback.
- **A: grid_restart's vacuous ∃ sim conjunct**: It follows from ⟨gridSim, grid_certifies⟩. It is replaced by naming the rebuilt restartClosedSim.
- **C: absorb_unit with Δ ≤ ρ and conclusion at Δ; separate list-only converse body; composite_first over hypothetical data**: The ρ form is stronger and needs no premise. It is what lets one generic converse carry the drift. A separate body would duplicate the substrate accounting. Concrete gapCoarse data replaces the ∀ form.
- **D: HeldStep.hide, whole_coarse_absorb_fails, tree routes for failures, a tree-form iff at δ > 0**: HeldStep.hide is hideWith by delta. whole_coarse_absorb_fails is the first cut and adds no law. The failure proofs go directly through the root's own gain. The exact iff is in the root's gain; the tree bound is strictly weaker off the diagonal.
- **D: a separate drift-law body copying the substrate half**: It becomes a one-line call of coarsened_closed_absorb_unit_of_reflect.

## Kept open

Still open after this round:

1. B. Vertical composition under a lower path level. It waits for a new-reach witness beyond coarsen∘comp and for a MultiScaleViability train. Two related questions stay open: a modulus form of transport for expansive lower levels, and lower levels without a restart (tubeSim at D > 0).
2. Monotonicity of lax closability in the stride.
3. Independence of BlockCross's excursion clause. It is argued; a witness is owed.
4. A closed criterion for relational macros. Only the Gfp normal form is proved. AllTraceRestart / BranchWitness stays open.
5. The closed-first comparison at drift δ > 0. The δ = 120 remark stands.
6. Domination on the substrate side, and the peak bound below absorption.
7. F3. Rewire coarsenPath onto HeldStep. Also open here: a HeldStep.composeList law and closedMacroProcess_det.
8. F1/F2. These go on the next PolyComposition rebuild.
9. Helper homes. Move the listMax and composeListPathSim lemmas into OpenComposition, OpenLaxComposition and CoreHelpers, and exists_postFixed_iff_gfp into Kernel.Modal, each at that module's next edit.
10. Integrator work at landing. These are outside the lanes and pass through the queue:
   - KERNEL.md §2.3: name laxCertifies_iff_blockCross for strides ≥ 2; drop live; state the parts-first iff at every drift; add the domination converse and strictness. Re-stamp the zh edition.
   - The root Becoming.lean summary paragraph, only if it is hand-written; otherwise regenerate it.
   - The README rows.
   - Record anchors in lax-multi-scale-viability.json: restartSim is replaced by restartClosedSim and the new names. Also update the coupled-laxity record lists.
   - The CL4/CL5 NOTE/VERDICT open lists, a places rerun, and the registry via the core run.
