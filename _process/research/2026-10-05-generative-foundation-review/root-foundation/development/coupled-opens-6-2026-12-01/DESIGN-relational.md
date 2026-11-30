# CL6 · Relational unit macros

A fine block needs one bounded successor from each macro epoch point for each fine course. The guard's margin covers every macro state reachable from the initial reading. Those two quantifiers already occur in the CL5 normal form. At unit stride the radius can be prescribed on both sides of the iff. The only excursion has length zero, so take β = id and η = 0. Write γ r = α r + ε. The canonical family is the greatest fixed point of the existing block operator. The criterion asks for membership at the reading of each reached fine state at its exact time. This is a fixed-point criterion, with no claim of decidability or elimination of recursive successor choices.

The all-traces proposal fixes the macro epochs to the endpoints of every macro trace restarted at a fine reading at a block boundary. A fine trace `w` can restart at boundary `k` when `σ 0 + w.length = σ k`. At each comparison boundary, every full fine course needs some bounded macro successor, which can depend on that course. Each shorter course must satisfy the excursion bound at the current macro endpoint. Every successor extends the witnessing macro trace, so `allTraceRestart_iff_blockRestartClosed` characterizes restart closure of this particular family at any schedule. At a strict schedule, monotone gains with `r ≤ β r`, absorption at `Δ`, and the reach margin at `β Δ + η` then give a closing by `laxCertifies_iff_blockRestartClosed`.

Starting from 5, the branch witness closes at radius zero. The all-traces bounds alone admit constant gain 3, excursion gain `id`, and zero slacks. Every full unit course ends at 7, every restarted macro endpoint has a successor at most 10, and every shorter course is empty. The witness theorem excludes parameters satisfying the all-traces bounds, absorption, and the reach margin at `Δ` together.

The fix pass edits only the telling of these results and of the two cited path and swap results. The transfer theorem gives radius `β Δ + η`, whose comparison with `Δ` for a general path simulation requires a separate argument. The swap theorem identifies the endpoint of every existing macro step. The Lean statements and proof bodies are those of the reviewed overlay. Rebuild and audit `Becoming.StrideTube` alone.

## Exact new declarations

Inside the existing Becoming namespace with its universe and implicit process variables. Proof bodies below are omitted.

```lean
theorem unitCertifiesAt_iff_restartGfp (P : Process S A) (R : Process Q B) (π : S → Q)
    (M : SlackDist Q) (G : S → Prop) (s₀ : S) (Δ : Nat) :
    (∃ sim : LaxSim P R π id M, sim.UnitCertifiesAt G s₀ Δ) ↔
      ReachMargin π M R G s₀ Δ ∧ ∃ γ : Nat → Nat,
        (∀ {a b : Nat}, a ≤ b → γ a ≤ γ b) ∧ γ Δ ≤ Δ ∧
        ∀ (w : List A) (s : S), Trace P s₀ w s →
          Becoming.Kernel.Modal.Gfp (BlockRestartOp P π M R id s₀ γ id 0 0) (w.length, π s)

def restartTraceEnds (P : Process S A) (π : S → Q) (R : Process Q B) (σ : Nat → Nat)
    (s₀ : S) (p : Nat × Q) : Prop :=
  ∃ (k : Nat) (w : List A) (u : S) (v : List B), σ 0 + w.length = σ k ∧
    Trace P s₀ w u ∧ Trace R (π u) v p.2 ∧ k + v.length = p.1

def AllTraceRestart (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) : Prop :=
  ∀ p, restartTraceEnds P π R σ s₀ p →
    BlockRestartOp P π M R σ s₀ α β ε η (fun _ => True) p

theorem allTraceRestart_iff_blockRestartClosed {σ : Nat → Nat} {s₀ : S}
    {α β : Nat → Nat} {ε η : Nat} :
    AllTraceRestart P π M R σ s₀ α β ε η ↔
      BlockRestartClosed P π M R σ s₀ α β ε η (restartTraceEnds P π R σ s₀)

namespace BranchWitness

def P : Process Nat Unit := detProcess (fun _ => 7)

def R : Process Nat Unit :=
  ⟨fun q _ q' => ((q = 5 ∨ q = 7) ∧ q' = 7) ∨ (q = 5 ∧ q' = 6) ∨
    ((q = 6 ∨ q = 10) ∧ q' = 10)⟩

def G (u : Nat) : Prop := 5 ≤ u

theorem choice_needed :
    (∃ sim : LaxSim P R id id SlackDist.drop, sim.UnitCertifiesAt G 5 0) ∧
    ¬ ∃ (α β : Nat → Nat) (ε η Δ : Nat), α Δ + ε ≤ Δ ∧
      AllTraceRestart P id SlackDist.drop R id 5 α β ε η ∧ ReachMargin id SlackDist.drop R G 5 Δ

end BranchWitness
```

## Reuse and changes

* Use `unitTight.blockRestartClosed`, `UnitCertifiesAt.reachMargin` and greatestness for necessity. For sufficiency, post-fixity of the Gfp and the reached readings supply the two fields of `BlockRestartClosed`. Use `restartClosedSim` and macro reach as certificate, at the specified radius.
* The reverse implication of `unitCertifiesAt_iff_crossRestart` will call the fixed-radius relational iff with γ r = α r + ε, using the post-fixed family supplied by `cross.blockCross_id.blockRestartClosed`. Its forward implication already extracts the actual simulation's gains. Only this existing proof body changes. All existing names and statement texts stay byte-identical. Add a short module docstring pointer.
* Use trace concatenation in the all-traces forward direction, and `blockRestartOp_mono` in the reverse direction. Use the fixed-radius iff for the positive witness. A time-independent post-fixed family consisting of 5 and 7 suffices. Every fine step ends at 7, and either epoch point can step to 7. The guard holds throughout the full macro reach, including 6 and 10.
* Relative to the recorded sketch, the fine step is constant on the entire state space and both macro branches use the same action. The two graphs from 5 are exactly those in the lead. This isolates branching of the relation even with the action specified. The negative theorem drops monotonicity and allows any excursion parameters.

## Falsifiers and cost

* The iff fails if tightening loses the prescribed radius or if reached Gfp membership fails to give successors that remain in the same family.
* The all-traces correspondence fails if extending a macro trace loses the endpoint's block index, including at a nonzero schedule origin.
* A closing at zero fails if the selected family must include 6, or the guard fails on its full reach margin. Conversely the all-traces candidate would survive if any absorbing parameters with that margin covered the test. At q = 5 and fine reading 4 the margin forces Δ = 0. At time one compare fine reading 7 with q = 6, reached from 5. Their drop is zero, and the sole successor of 6 is 10, three above the next fine reading 7.
* A changed existing statement, module warning, authored axiom dependency or non-admitted environment-audit entry rejects the patch.
* Only Becoming.StrideTube changes. Its only direct Lean importer in this package is the aggregate Becoming. The requested scratch run targets the leaf alone and may reuse all imported objects. No import changes.
* The final CL6 relational assignment supplies the lane claim and overlay. The earlier CL5 stride directory holds an earlier build. All lane files go under tmp/cl6/relational.
