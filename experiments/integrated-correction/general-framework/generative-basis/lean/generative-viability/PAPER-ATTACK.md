# Stage 1 Paper Attack & Falsification Gate: Compact Constructive Generative Core (`GenerativeViability`)

> **Stage-2 implementation status (27 November 2026):** Machine-checked in Lean `v4.30.0-rc2` across `GenerativeViability/{Core,ContinuousFEPBridge,DynamicSubalgebraBoundary}.lean` (`generative-viability-verification.json`); see [ONE-PAGE-GENERATIVE-CORE.md](ONE-PAGE-GENERATIVE-CORE.md) for verified theorem names and exact scope updates. Note: `DynamicSubalgebraBoundary.lean` imports `QuantumOperatorLayer.{QuantumOperatorBase, IncompatibleObservables, SubalgebraBoundary}` (not `PetzRecovery`), and §1.2 (`empirical_residual_triggers_split_proposal`) and §2.1 (`refined_macro_kernel_certifies_viability` `Δ = 1 / 10` impossibility vs `1 / 8` `sharpMacroKernel` sharpness) are synced below to the verified Stage-2 signatures.

*AI-written architectural specification and adversarial audit (27 November 2026) on branch `feat/generative-viability-core-20261127`, under [AGENTS.md](../../../../../../AGENTS.md) and [08-METHOD.md](../../../../../../theories/becoming/chapters/08-METHOD.md). Frozen Tier A `Becoming/*.lean` files are untouched; no `.lean` or `.py` files are created in Stage 1.*

---

## 0. Purpose, Method Alignment & Technical Contracts

### 0.1 Why `GenerativeViability` Exists
`Becoming` (`L1`, `0` axioms) and its `L2`/`L3` peripheries (`ObservationalFidelity`, `AlignmentReals`, `QuantumOperatorLayer`) prove sharp obstructions (blindness, drain, lag, capture lock, fiber splits, non-commutative incompatibility) alongside constructive mechanisms (`EndogenousHeadroomDP`, `DynamicSiteCapDiscovery`, `HandoffOptionEntry`, `OpenEndedComposition`, `SeamLoop`). `GenerativeViability` unifies these around one compact variational cone:

$$\mathrm{floor} + V_O(b) + \mathrm{ifaceDraw}(O) \;\le\; \mathrm{reserve},$$

showing constructively how finite observation partitions `O` refine under receipt-driven headroom gates, balance coarse fiber-split headroom against fine interface upkeep, pool complementary observations, and connect to both real-valued contraction/variational bridges (`L2`) and Type I subalgebra widening/disturbance (`L3`).

### 0.2 `08-METHOD.md` Compliance (Four Questions, Five-Step Test, Rule 2)
- **Four Questions:**
  1. *Respect:* Configurations are grouped by partition readout `O.obs x₁ = O.obs x₂` and distinguished by action-draw differences on `fiber xs O b`.
  2. *One relation with two ends:* `(O, ∂O, V_O, ifaceDraw O)` and `(reserve, renewal, floor)` are coupled ends of one physical transition `(next, stepDraw, renewal)`, never independent substances.
  3. *Separateness shown, not assumed:* Boundaries `∂O` and Type I centers `Z(A) = A ⊓ A'` are induced from equivalence kernels or subalgebras, not supplied as static walls.
  4. *Explicit comparator for "better":* Every improvement claim specifies exact `Nat`/`ExtNat`/`ℝ` inequalities on `totalBurden` or `worstTotalBurden` relative to a fixed plant and `floor ≤ reserve` invariant.
- **Rule 2 & Naming:** All `GenerativeViability` claims below are **Stage-2 targets** (never asserted as already proved in Lean). Matching any physical or AI system to `(next, stepDraw, renewal, floor, ifaceDraw)` is fallible recognition, tested against `C1–C4`. All identifiers and prose follow `08-METHOD.md` naming principles (`ifaceDraw`, `coordDraw`, `jointFiberGain`, `drainDraw`, `postProposalGate`, `nonDrainGate`, `net_draining_partner`, `sharedReserve`).

### 0.3 Board Rule 9 Placement ("Generalize Below, Not Beside")
We explicitly separate **generalizations/unifications** from **bridge leaves**:
- **`L1` (`GenerativeViability/Core.lean`, `0` axioms):** Derives `V_O(b)` as the **1-step specialization** of `Becoming.EndogenousHeadroomDP.V0` (`:252`), lifts multi-step probes via `EndogenousHeadroomDP.V` / `minHeadroom_le_iff_exists_strategy` (`:447`), joins two-loop composition via `Becoming.OpenComposition.OpenComponent.compose` (`:259`), `composeContract` (`:274`), and `compose_close_interchange` (`:984`), reuses `Becoming.HandoffOptionEntry.post_proposal_revocable_gate_retains_all` (`:1907`) and `Becoming.Viability.{Kernel, Certificate}` (`:58, :62`), connects congruence to `Becoming.ProjectedLaws.FibreConsistent` (`:58`) and `Becoming.HeldForReading.leastThrough` (`:1000`), and calls `Becoming.dynamicsLaw_admits_rival` (`Significance.lean:303`) and `Becoming.dynamicsLaw_cannot_entail_unrestricted` (`Significance.lean:316`).
- **`L2` (`GenerativeViability/ContinuousFEPBridge.lean`, Mathlib):** **Bridge leaf** importing `GenerativeViability.Core`, `ObservationalFidelity`, `AlignmentReals`, `FreeEnergyReals`, and `ExpectedFreeEnergyReals`.
- **`L3` (`GenerativeViability/DynamicSubalgebraBoundary.lean`, Mathlib):** **Bridge leaf** importing `GenerativeViability.Core`, `QuantumOperatorLayer.{QuantumOperatorBase, IncompatibleObservables, SubalgebraBoundary}`, including an explicit commutative reduction on sector-pure diagonal states back to L1 `fiberHeadroom`.

### 0.4 Prebuilt Mathlib `.olean` Whitelist & `0`-Axiom Contract
- **Toolchain & Pinned Mathlib:** `leanprover/lean4:v4.30.0-rc2`; Mathlib revision `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa` (all `3,549` `.olean`s verified against Lake binary-hash sidecars).
- **Direct-import whitelist:**
  - `L1` (`Core.lean`): **ZERO Mathlib imports**. Uses `Init` + `Becoming` modules only. (*Transitive-import note:* `Becoming.RelSpan` imports `GenerativeCore` which transitively imports `Std`, so the exact contract is **zero Mathlib imports and empty `#print axioms` `[]`**.)
  - `L2` (`ContinuousFEPBridge.lean`): `Mathlib.Data.Real.Basic`, `Mathlib.Data.Finset.Basic`, `Mathlib.Algebra.BigOperators.Field`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Analysis.SpecialFunctions.Log.Deriv`, `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog`, `Mathlib.Tactic`.
  - `L3` (`DynamicSubalgebraBoundary.lean`): `Mathlib.Algebra.Star.Subalgebra`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Algebra.Order.Floor.Defs`, `Mathlib.Algebra.Order.Floor.Ring`.
  - **Forbidden (NOT prebuilt):** `Mathlib.LinearAlgebra.Matrix.{PosDef,Hermitian}`, `Mathlib.Analysis.Matrix.*`, `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.*`, `Mathlib.Analysis.InnerProductSpace.Spectrum`, `Mathlib.Analysis.CStarAlgebra.Matrix`.
- **Declaration-level `0`-axiom rules for `L1` `Core.lean`:**
  1. Never use `open Classical`, `omega` (which pulls `[propext, Classical.choice, Quot.sound]`), `Nat.beq_eq`, `List.mem_filter`, `ExtNat.fin.injEq`, or `Nat.lt_sub_iff_add_lt`.
  2. Use `CoreHelpers.natBeq_true_iff`, `CoreHelpers.natBle_true_iff`, `Becoming.ListTests.mem_filter_iff` (`Prelude.lean:320`), `ExtNat.fin.inj`, and explicit additive witnesses. Audit **every** exported declaration and helper with `#print axioms` = `[]`.

---

## 1. Layer 1 (`GenerativeViability/Core.lean`, `0` Axioms)

### 1.1 Closed-Loop Plant, Helpers, and Inductive Floor Safety
Let `X, Act : Type`, `xs : List X` (`hNe : xs ≠ []`, `hNodup : xs.Nodup`, `eqX : X → X → Bool`, `eqX_iff`), and `acts : List Act` (`hActs : acts ≠ []`).
- **Physical `Plant X Act`:** fields `next : X → Act → X`, `stepDraw : X → Act → Nat`, `renewal : X → Act → Nat`, `infeasible : X → Act → Bool`, `floor : Nat`. Derived `stepDebit (P : Plant X Act) (x : X) (a : Act) : ExtNat := if P.infeasible x a then .inf else .fin (P.stepDraw x a)`.
- **`Partition X` (no non-positive self-reference):** fields `obs : X → Nat`, `boundarySize : Nat`; external `ifaceDraw : Partition X → Nat`.
- **Complete Helper Definitions (`Core.lean`):**
  - `extLt : ExtNat → ExtNat → Bool` (`fin a < fin b := Nat.blt a b`; `fin _ < inf := true`; `inf < _ := false`), `abbrev ExtLt x y := extLt x y = true`.
  - `dedupNat : List Nat → List Nat` (recursive insertion with `Nat.beq` membership check), `classCount (xs : List X) (O : Partition X) : Nat := (dedupNat (xs.map O.obs)).length`.
  - `pairCode (a b : Nat) : Nat := ((a + b) * (a + b + 1)) / 2 + b` (Cantor pairing with `0`-axiom `pairCode_inj`), `splitBy (O : Partition X) (p : Probe X) : Partition X := ⟨fun y => pairCode (O.obs y) (p.read y), O.boundarySize + 1⟩`.
  - `Refines (xs : List X) (O' O : Partition X) : Prop := ∀ x ∈ xs, ∀ y ∈ xs, O'.obs x = O'.obs y → O.obs x = O.obs y`.
  - `prodOnt (O₁ O₂ : Partition X) : Partition X := ⟨fun y => pairCode (O₁.obs y) (O₂.obs y), O₁.boundarySize + O₂.boundarySize⟩`.
  - `fiber (xs : List X) (O : Partition X) (b : Nat) : List X := xs.filter (fun y => Nat.beq (O.obs y) b)`.
  - `fiberBelief (O : Partition X) (b : Nat) (x : X) : Option Nat := if Nat.beq (O.obs x) b then some 0 else none`.
  - `fiberHeadroom xs acts stepDebit O b := EndogenousHeadroomDP.V0 acts xs (fun a x => stepDebit x a) (fiberBelief O b)`.
  - `totalBurden xs acts stepDebit ifaceDraw O b := extAdd (fiberHeadroom xs acts stepDebit O b) (.fin (ifaceDraw O))`.
  - `worstTotalBurden xs acts stepDebit ifaceDraw O := EndogenousHeadroomDP.foldExtMax xs (fun x => totalBurden xs acts stepDebit ifaceDraw O (O.obs x))`.
  - `FiberViable P xs acts ifaceDraw resMap O b := ∃ a ∈ acts, ∀ y ∈ fiber xs O b, P.infeasible y a = false ∧ P.floor + P.stepDraw y a + ifaceDraw O ≤ resMap y`.
- **Physical Reserve Update & Inductive Safety (`InductiveRenewSafe → Viability.Certificate`):**
  Let `probeDebitOf : Option (Nat × Probe X) → Nat | none => 0 | some (_, p) => p.probeDraw`.
  For debit `d := P.stepDraw x a + ifaceDraw O' + probeDebitOf pOpt`, `stepReserve res d renew := (res - d) + renew`.
  - `ReceiptEntry` has `(obsClass : Nat, obsRes : Nat, probeRead : Option (Nat × Nat))` (macro class, observed reserve, optional `(probeIdx, probeOutcome)`), and `ReceiptHistory := List ReceiptEntry`.
    Because each accepted probe updates `O' := splitBy O p` immediately (`O'.obs` already encodes every accepted probe outcome on `st.x`), define total accessors `latestObsClass : ReceiptHistory → Nat | [] => 0 | e :: _ => e.obsClass` and `resLB : ReceiptHistory → Nat | [] => 0 | e :: _ => e.obsRes`.
  - `ClosedState X` fields: `x : X`, `res : Nat`, `O : Partition X`, `hist : ReceiptHistory`, `splitsTaken : Nat`.
  - `initClosedState O₀ x₀ res₀ := ⟨x₀, res₀, O₀, [⟨O₀.obs x₀, res₀, none⟩], 0⟩`.
  - `SafeConfigSet P xs acts ifaceDraw st := st.x ∈ xs ∧ latestObsClass st.hist = st.O.obs st.x ∧ resLB st.hist = st.res ∧ ExtLe (extAdd (.fin P.floor) (totalBurden xs acts P.stepDebit ifaceDraw st.O (st.O.obs st.x))) (.fin st.res)` *(requiring history consistency AND current-fiber safety)*.
  - `InductiveRenewSafe P xs acts ifaceDraw probes fallback (Inv : ClosedState X → Prop)` states:
    1. `∀ st, Inv st → SafeConfigSet P xs acts ifaceDraw st`, and
    2. for every `st` satisfying `Inv st`, let `pOpt := selectProbe xs acts P.stepDebit ifaceDraw P.floor st.O probes st.hist`, `O' := match pOpt with | none => st.O | some (_, p) => splitBy st.O p`, `b' := match pOpt with | none => latestObsClass st.hist | some (_, p) => pairCode (latestObsClass st.hist) (p.read st.x)`, and `a* := selectAction xs acts P.stepDebit O' b' fallback`; then `P.infeasible st.x a* = false`, `P.floor + P.stepDraw st.x a* + ifaceDraw O' + probeDebitOf pOpt ≤ st.res` (pre-renewal safety), and `Inv (closedLoopStep P xs acts ifaceDraw probes fallback st)` (inductive preservation; e.g., in Tier B, `Inv` enforces receipt consistency plus the explicit 3-case pairing `(st.x = p0 ∧ st.O = O₀ ∧ 4 ≤ st.res) ∨ ((st.x = p1a ∨ st.x = p1b) ∧ st.O = O₀ ∧ 7 ≤ st.res) ∨ ((st.x = p1a ∨ st.x = p1b) ∧ st.O = O_fine ∧ 6 ≤ st.res)`).
  - **Target Bridge (`inductiveRenewSafe_gives_certificate`):** Assuming `hClosed : ∀ x ∈ xs, ∀ a ∈ acts, P.next x a ∈ xs`, `hActs : acts ≠ []`, and `hFallback : fallback ∈ acts`, `InductiveRenewSafe P xs acts ifaceDraw probes fallback Inv → Becoming.Viability.Certificate (closedLoopProcess P xs acts ifaceDraw probes fallback) (fun st => P.floor ≤ st.res) Inv`, immediately yielding `Becoming.Viability.Kernel` (`∀ t, P.floor ≤ (closedLoopTrace ... t).res`) from `hInitSafe : Inv (initClosedState O₀ x₀ res₀)`.

### 1.2 Theorem Family 1 — Receipt-Driven Online Refinement (`R`)
- **Public Receipt Controller (No `x : X` Argument):**
  `Probe X` has `(read : X → Nat, probeDraw : Nat)`.
  Define `compatible (xs : List X) (O : Partition X) (hist : ReceiptHistory) : List X := fiber xs O (latestObsClass hist)`.
  `selectProbe (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat) (floor : Nat) (O : Partition X) (probes : List (Probe X)) (hist : ReceiptHistory) : Option (Nat × Probe X)` picks the first indexed `(idx, p)` in `probes` satisfying `RefineAdmissible (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) p`, where `RefineAdmissible dom ... O resBound p` requires:
  1. `classCount dom O < classCount dom (splitBy O p)` (proper split on `dom`, which implies `classCount xs O < classCount xs (splitBy O p)` because `splitBy O p` refines `O` everywhere and `dom ⊆ xs`),
  2. `ExtLt (worstTotalBurden dom acts stepDebit ifaceDraw (splitBy O p)) (worstTotalBurden dom acts stepDebit ifaceDraw O)`,
  3. `ExtLe (extAdd (.fin (floor + p.probeDraw)) (worstTotalBurden dom acts stepDebit ifaceDraw (splitBy O p))) (.fin resBound)`.
- **Unified Closed-Loop Process (`closedLoopStep`, `closedLoopProcess`, `closedLoopTrace`):**
  `selectAction (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat) (O : Partition X) (b : Nat) (fallback : Act) : Act` returns `EndogenousHeadroomDP.pickMin (fun a => EndogenousHeadroomDP.foldExtMax (fiber xs O b) (fun y => stepDebit y a)) fallback acts` (note: reading `b := latestObsClass hist_post`, never hidden `st.x` directly!).
  `closedLoopStep P xs acts ifaceDraw probes fallback st`:
  - computes `pOpt := selectProbe xs acts P.stepDebit ifaceDraw P.floor st.O probes st.hist`;
  - if `some (idx, p)`, sets `O' := splitBy st.O p`, `b' := pairCode (latestObsClass st.hist) (p.read st.x)` (`= O'.obs st.x`), forms post-outcome `hist_post := ⟨b', st.res - p.probeDraw, some (idx, p.read st.x)⟩ :: st.hist`, selects `a* := selectAction xs acts P.stepDebit O' (latestObsClass hist_post) fallback`, computes `x' := P.next st.x a*`, `res' := stepReserve st.res (p.probeDraw + P.stepDraw st.x a* + ifaceDraw O') (P.renewal st.x a*)`, and returns `⟨x', res', O', ⟨O'.obs x', res', none⟩ :: hist_post, st.splitsTaken + 1⟩`;
  - if `none`, keeps `O' := st.O`, `a* := selectAction xs acts P.stepDebit st.O (latestObsClass st.hist) fallback`, `x' := P.next st.x a*`, `res' := stepReserve st.res (P.stepDraw st.x a* + ifaceDraw st.O) (P.renewal st.x a*)`, and returns `⟨x', res', st.O, ⟨st.O.obs x', res', none⟩ :: st.hist, st.splitsTaken⟩`.
  `closedLoopProcess P xs acts ifaceDraw probes fallback := Becoming.Viability.disturbed (fun st (_ : Unit) => closedLoopStep P xs acts ifaceDraw probes fallback st) (fun _ => True)`, and `closedLoopTrace ... t` iterates `closedLoopStep` `t` times from `initClosedState O₀ x₀ res₀`.
- **Empirical Residual Trigger (`empirical_residual_triggers_split_proposal`):** When micro `stepDebit` is unknown, observing two runs with equal `O₀`-observations across one `closedLoopStep` (from equal initial observations and reserve) and differing post-step `resLB` proves `x₁ ≠ x₂`, and given a fiber-separating probe bank `probes`, `∃ p ∈ probes` triggering `CandidateSplitProposal` and strict `classCount` increase (scoped strictly to *proposal triggering*; certifying strict burden drop on untried actions requires a model or certified debit bounds).
- **Exact Stage 2 Lean Signatures (`Core.lean`):**
  ```lean
  theorem fiberHeadroom_mono_of_refines {X Act : Type}
      (xs : List X) (acts : List Act)
      (stepDebit : X → Act → ExtNat) (O O' : Partition X)
      (hRef : Refines xs O' O) (x : X) (hx : x ∈ xs) :
      ExtLe (fiberHeadroom xs acts stepDebit O' (O'.obs x))
            (fiberHeadroom xs acts stepDebit O (O.obs x))

  theorem noise_split_weakly_worsens_and_strict_of_fin {X Act : Type}
      (xs : List X) (acts : List Act) (hActs : acts ≠ [])
      (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
      (O O' : Partition X) (hRef : Refines xs O' O)
      (hNoise : ∀ x ∈ xs, ∀ y ∈ xs, O.obs x = O.obs y → ∀ a ∈ acts, stepDebit x a = stepDebit y a)
      (hIface : ifaceDraw O ≤ ifaceDraw O') (x : X) (hx : x ∈ xs) :
      ExtLe (totalBurden xs acts stepDebit ifaceDraw O (O.obs x))
            (totalBurden xs acts stepDebit ifaceDraw O' (O'.obs x)) ∧
      (∀ v : Nat, fiberHeadroom xs acts stepDebit O (O.obs x) = .fin v →
        ifaceDraw O < ifaceDraw O' →
        ExtLt (totalBurden xs acts stepDebit ifaceDraw O (O.obs x))
              (totalBurden xs acts stepDebit ifaceDraw O' (O'.obs x)))

  theorem headroom_gated_refinement_bound_and_kernel {X Act : Type}
      (P : Plant X Act) (xs : List X) (hNe : xs ≠ []) (hNodup : xs.Nodup)
      (acts : List Act) (hActs : acts ≠ []) (ifaceDraw : Partition X → Nat)
      (probes : List (Probe X)) (O₀ : Partition X)
      (x₀ : X) (hx₀ : x₀ ∈ xs) (res₀ : Nat) (fallback : Act) (hFallback : fallback ∈ acts)
      (Inv : ClosedState X → Prop)
      (hClosed : ∀ x ∈ xs, ∀ a ∈ acts, P.next x a ∈ xs)
      (hRenew : InductiveRenewSafe P xs acts ifaceDraw probes fallback Inv)
      (hInitSafe : Inv (initClosedState O₀ x₀ res₀)) :
      (∀ t : Nat,
        (closedLoopTrace P xs acts ifaceDraw probes fallback O₀ x₀ res₀ t).splitsTaken ≤
          xs.length - classCount xs O₀) ∧
      (∀ t : Nat,
        let st := closedLoopTrace P xs acts ifaceDraw probes fallback O₀ x₀ res₀ t
        selectProbe xs acts P.stepDebit ifaceDraw P.floor st.O probes st.hist = none →
        ∀ p ∈ probes, ¬ RefineAdmissible (compatible xs st.O st.hist) acts P.stepDebit ifaceDraw P.floor st.O (resLB st.hist) p) ∧
      Becoming.Viability.Kernel (closedLoopProcess P xs acts ifaceDraw probes fallback)
        (fun st => P.floor ≤ st.res) (initClosedState O₀ x₀ res₀)

  theorem two_runs_same_post_history_agree {X Act : Type}
      (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
      (ifaceDraw : Partition X → Nat) (floor : Nat) (probes : List (Probe X)) (fallback : Act)
      (st₁ st₂ : ClosedState X) (hO : st₁.O = st₂.O) (hH : st₁.hist = st₂.hist)
      (hMatch₁ : latestObsClass st₁.hist = st₁.O.obs st₁.x)
      (hMatch₂ : latestObsClass st₂.hist = st₂.O.obs st₂.x)
      (hProbeOut : ∀ idx p,
        selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist = some (idx, p) →
        p.read st₁.x = p.read st₂.x) :
      selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist =
        selectProbe xs acts stepDebit ifaceDraw floor st₂.O probes st₂.hist ∧
      executedAction xs acts stepDebit ifaceDraw floor probes fallback st₁ =
        executedAction xs acts stepDebit ifaceDraw floor probes fallback st₂
  ```
  *(Where `executedAction` returns the action chosen by `closedLoopStep` from post-outcome `hist_post` on `some` and from `st.hist` on `none` — covering both probe branches! Paired with `xor_greedy_single_probe_stalls` showing 4 Boolean worlds `(0,4),(4,0),(4,0),(0,4)` where 1-probe greedy `R` stalls at `V = 4` while `EndogenousHeadroomDP.V` at `k = 2` attains `V = 0` for zero-draw probes and `V = 2` for unit-draw probes, plus `ProjectedLaws.FibreConsistent` congruence theorem!)*

### 1.3 Theorem Family 2 — Endogenous Boundary Interior & Optimality
- **`boundary_sweet_spot_sandwich`** & **`pickMin_partition_optimal`** (invoking `EndogenousHeadroomDP.pickMin_le` `:192`):
  ```lean
  theorem boundary_sweet_spot_sandwich {X Act : Type}
      (xs : List X) (hNe : xs ≠ []) (acts : List Act) (hActs : acts ≠ [])
      (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
      (hIfaceMono : ∀ O₁ O₂, classCount xs O₁ ≤ classCount xs O₂ → ifaceDraw O₁ ≤ ifaceDraw O₂)
      (O_coarse O_star O_fine : Partition X) (floor R_max : Nat)
      (hCoarseFail : ∃ x ∈ xs, ExtLt (.fin R_max) (extAdd (.fin floor) (fiberHeadroom xs acts stepDebit O_coarse (O_coarse.obs x))))
      (hFineFail : R_max < floor + ifaceDraw O_fine)
      (hViable : ExtLe (extAdd (.fin floor) (worstTotalBurden xs acts stepDebit ifaceDraw O_star)) (.fin R_max))
      (hRefCoarse : Refines xs O_star O_coarse) :
      (∃ x ∈ xs, ExtLt (.fin R_max) (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_coarse (O_coarse.obs x)))) ∧
      (∀ x ∈ xs, ExtLt (.fin R_max) (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_fine (O_fine.obs x)))) ∧
      classCount xs O_coarse < classCount xs O_star ∧
      classCount xs O_star < classCount xs O_fine
  ```

### 1.4 Theorem Family 3 — Compositional Witness Pooling & Shared-Reserve Gates (`⊗`)
1. **Shared-Plant Marginal Witness Pooling (`prodOnt O₁ O₂`):** Fix pooled interface draw `prodIfaceDraw := ifaceDraw O₁ + coordDraw`.
   - `prodOnt_jointFiberGain_nonneg`: Since `prodOnt O₁ O₂` refines `O₁`, `fiberHeadroom_mono_of_refines` proves `∃ gain : Nat, v₁₂ + gain = v₁` whenever finite.
   - `redundant_witness_worsens_burden`: If `Refines xs O₁ O₂`, `fiberHeadroom` is identical (`gain = 0`); total burden weakly worsens unconditionally and strictly worsens when finite (`= .fin v₁`) and `0 < coordDraw`.
   - `complementary_xor_strict_gain_witness`: Concrete 4-state XOR witness where `V_{O₁} = 4`, `V_{O₂} = 4`, `V_{O₁⊗O₂} = 0` (`gain = 4`), with arithmetic threshold corollary `v₁₂ + (ifaceDraw O₁ + coordDraw) < v₁ + ifaceDraw O₁ ↔ coordDraw < v₁ - v₁₂`.
2. **Two-Loop `OpenComponent` Composition (`openComponents_compose_preserves_kernel`):**
   Given two `Becoming.OpenComposition.OpenComponent` loops `C₁, C₂` sharing `Ext` with valid `InterfaceContract`s `K₁, K₂`, invoking `OpenComponent.compose` (`:259`), `composeContract` (`:274`), and `OpenComposition.compose_close_interchange` (`:984`) under explicit `Ext`-draw-within-renewal margin (`∀ s₁ s₂ e, C₁.drawExt s₁ e + C₂.drawExt s₂ e ≤ poolRenewal e`) yields a composed `Viability.Kernel`.
3. **Renewal-First Shared-Reserve Process (`SharedPoolProcess`, `0 < floor ≤ R₀`, `d₁ ≤ Y`):**
   Explicitly typed separately from pre-renewal `Plant` (since renewal `Y + c₂` arrives before step debits `d₁ + d₂`):
   - `sharedOrbitUncond`: `R(t+1) = (R(t) + Y + c₂) - (d₁ + d₂)` breaches `< floor` in finite steps (`≤ (R₀ - floor)/(d₁ + d₂ - Y - c₂) + 1`) when the **joint pair drains** (`Y + c₂ < d₁ + d₂`) and `0 < floor`.
   - `postProposalHeadroomGate` (`floor + d₁ + d₂ ≤ R + Y + c₂`, falling back to solo `R + Y - d₁`): under `floor ≤ R₀` and `d₁ ≤ Y`, preserves `∀ t, floor ≤ R(t)` (`Viability.Kernel`), joining `HandoffOptionEntry.post_proposal_revocable_gate_retains_all`.
   - `strictNonDrainGate` (`postProposalHeadroomGate ∧ d₂ ≤ c₂`): under `floor ≤ R₀` and `d₁ ≤ Y`, rejects any **individually net-draining partner** (`c₂ < d₂`) immediately so `R(t)` is never pulled down to `floor`.

### 1.5 Non-Hollow `not_entails` Firewall
Define `GenViabilitySystem` bundling `(P, xs, acts, ifaceDraw, probes, fallback, O₀, x₀, res₀)` and `ClosedLoopKeepsFloorAndSplits (sys : GenViabilitySystem) : Prop` requiring `sys` to satisfy `headroom_gated_refinement_bound_and_kernel` (`Viability.Kernel` + `1 ≤ finalSt.splitsTaken`), prove `closedLoopKeepsFloorAndSplits_phaseSys` on a concrete nontrivial `Fin 3` plant (`R` splits, switches action, and preserves `floor`, contrasted with a failing unrefined run), and apply `Becoming.dynamicsLaw_admits_rival` (`Significance.lean:303`) and `Becoming.dynamicsLaw_cannot_entail_unrestricted` (`Significance.lean:316`).

---

## 2. Layer 2 (`ContinuousFEPBridge.lean`): Contraction, Dual-Branch Variational Bridge & Separation

1. **Concrete Refining Contraction (`viable_kernel_via_slack_refinement` & `refined_macro_kernel_certifies_viability`):**
   - Invokes `ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim` (`:793`) directly under `ε ≤ (1 - α) * Δ` and `d₀ ≤ Δ`.
   - Constructs a concrete `Fin 3` micro Markov kernel `K` (`0 ↦ (1/2, 0, 1/2)`, `1 ↦ (1/4, 1/2, 1/4)`, `2 ↦ (1/4, 1/4, 1/2)`) and two projections `f₀ : Fin 3 → Fin 2` (`0, 1 ↦ 0; 2 ↦ 1`, `coarseMacroKernel = fun _ => (1/2, 1/2)` with `rowDefect = 1/4`, `sharpMacroKernel = fun _ => (5/8, 3/8)` with exact `rowDefect = 1/8` everywhere) vs `f₁ = id : Fin 3 → Fin 3` (`L₁ = K`), proving the universal `α`-quantified impossibility wall at `Δ = 1/10` (`∀ M, ∀ α ≥ 0, ∃ u, 1/8 ≤ rowDefect coarseProj32 K M u ∧ (1 - α) * (1/10) < rowDefect coarseProj32 K M u`, whereas `sharpMacroKernel` meets `ε ≤ (1 - α)Δ` at `Δ = 1/8, α = 0`), while `f₁ = id` achieves `rowDefect = 0` and Dobrushin contraction `α₁ = 1/2 < 1`, hence `0 ≤ (1 - 1/2) * Δ` for all `Δ ≥ 0` (including `Δ = 1/10`), lifting safety to micro `Viability.Kernel`.
2. **State–Action–Belief Burden `J(O, a, q; τ)` (Dual Branches, `c_O := ifaceDraw O`):**
   Over `S : Finset U`, `q : U → ℝ`, prior `π : U → ℝ`, `loss : U → Act → ℝ`, `τ : ℝ`, and `c_O : ℝ := (ifaceDraw O : ℝ)`:
   $$J_{\mathrm{L2}}(O, a, q; \tau) := \sum_{u \in S} q(u)\,\mathrm{loss}(u, a) + \tau\,\mathrm{divergence}\; S\; q\; \pi + c_O.$$
   - **Adversarial Worst-Case Fiber Branch (`τ = 0`, `min_a sup_q`):** On any nonempty fiber `F ⊆ S` with finite debits `loss u a = (stepDraw u a : ℝ)`,
     $$\min_{a \in \mathrm{acts}}\; \sup_{q \in \Delta(F)} J_{\mathrm{L2}}(O, a, q; 0) = \min_{a \in \mathrm{acts}} \max_{u \in F} \mathrm{loss}(u, a) + c_O = (\mathrm{totalBurden}\; O\; b : \mathbb{R})$$
     (proved via point-mass distributions attaining the supremum on `F`).
   - **Belief Inference Branch (`τ = 1`, `inf_q`, fixed `a` with `loss u a = -Real.log (lik u)` and `p u = π u * lik u`):** Under `0 < π u`, `0 ≤ lik u`, `lik u = 0 → q u = 0`, `∑ q u = 1`, proves pointwise $J_{\mathrm{L2}}(O, a, q; 1) = \mathrm{FreeEnergy.freeEnergy}\; S\; q\; p + c_O$ (whose infimum over supported `q` equals `−Real.log (∑ u ∈ S, p u) + c_O`), and by `FreeEnergyReals.freeEnergy_eq_divergence_add_surprisal` (`:350`):
     $$\mathrm{floor} + J_{\mathrm{L2}}(O, a, q; 1) \le \mathrm{res} \iff \mathrm{divergence}\; S\; q\; (\mathrm{posterior}\; S\; p) \le (\mathrm{res} - \mathrm{floor} - c_O) + \log\Bigl(\sum_{u \in S} p_u\Bigr).$$
   - Also proves `ExpectedFreeEnergyReals` compatibility (`risk + ambiguity + c_O = -epistemic - pragmatic + c_O`), noting full behavioral equivalence with active `R` awaits an explicit policy-to-predictive-law map.
3. **Two-Tier Separation Witness (`two_world_exteroceptive_wall` & `phase_coupled_fixed_partition_wall`):**
   - *Tier A (2-World 5-Step Pigeonhole Wall, Unified `renewal = 0` & `closedLoopStep`):* Construct two worlds (`w₀, w₁ : Bool`) on one common plant with identical sensory likelihood `A _ () = 1` (`epistemic = 0`, `expectedFreeEnergy_same_of_coarse`), `R₀ = 6, floor = 1, renewal = 0`, and opposite safe actions (`a₀` draws `0` on `w₀` / `2` on `w₁`; `a₁` draws `2` on `w₀` / `0` on `w₁`), with recurring `ifaceDraw(O₀) = ifaceDraw(O_fine) = 0` and one-time splitting probe `probeDraw = 1`. By pigeonhole over `5` steps, **every** observation-only action sequence (`(a_0, ..., a_4) ∈ {a₀, a₁}^5`, even non-stationary dithering) uses `a₀` or `a₁` at least `3` times, draining `≥ 6` to `≤ 0 < 1` on one of `{w₀, w₁}` by `t = 5`. Under `closedLoopStep` on the exact same plant, `selectProbe` admits the probe immediately at `t = 0` (`1 + 1 + 0 + 0 = 2 ≤ 6`, lowering worst headroom `2 → 0`), splits `{w₀, w₁}`, and holds `R_t = 5 ≥ 1` in both worlds for all `t ≥ 1` under the exact same `renewal = 0` law.
   - *Tier B (Single Phase-Dependent Plant Wall):* On one 3-state plant (`{p0, p1a, p1b}`, `acts = [a₀, a₁]`, `R₀ = 4, floor = 1`, `ifaceDraw O := if classCount xs O ≤ 2 then 0 else 4`): at phase `0` (`p0`), `a₀` is feasible (`stepDraw = 0, renewal = 3, next p0 a₀ = p1b`) while `a₁` is infeasible (`infeasible p0 a₁ = true`); phase-`1` states self-loop (`next p1a _ = p1a`, `next p1b _ = p1b`), and on `(p1a, p1b)` actions `(a₀, a₁)` have draw rows `(0, 5), (5, 0)` with `renewal = 4` on the matching safe action (`0`) and `renewal = 0` on the mismatched action (`5`). Take `O₀ := {p0} | {p1a, p1b}` (`classCount = 2`, `ifaceDraw = 0`) and `O_fine := {p0} | {p1a} | {p1b}` (`classCount = 3`, `ifaceDraw = 4`).
     - Under fixed `O₀`: `p0`'s fiber `{p0}` has `V_{O₀}(p0) = 0` (`1 + 0 + 0 ≤ 4`, `R₁ = 7`, reaching `p1b`), where `pickMin` breaks the `[a₀, a₁]` coarse tie (`5 = 5`) in favor of `a₀`, drawing `5` (`renewal = 0`) on `p1b` and draining `7 → 2 → 0 < 1` by `t = 3`.
     - Under fixed `O_fine`: `t = 0` already violates `1 + 0 + 4 ≤ 4`.
     - Under `closedLoopStep` with inductive invariant `Inv` (receipt consistency plus `(x = p0, O₀, res ≥ 4) ∨ (phase 1, O₀, res ≥ 7) ∨ (phase 1, O_fine, res ≥ 6)`): `p0` is in `Inv` (`1 + 0 + 0 ≤ 4`) and stays at `O₀` at `t = 0` (`R₁ = 7`); at `t = 1` on `p1b`, `R` admits the probe splitting `{p1a, p1b}` to `O_fine` (`probeDraw = 1`: `1 + 1 + 0 + 4 = 6 ≤ 7`), selects safe `a₁` (`stepDraw = 0, renewal = 4`), yields post-step `R₂ = 7 - 5 + 4 = 6`, preserves `Inv`, and sustains `1 + 0 + 4 ≤ 6` forever!

---

## 3. Layer 3 (`DynamicSubalgebraBoundary.lean`): Operational Subalgebra Widening & Disturbance

1. **Operational L3 Widening on Distinguishable `(|+⟩, |−⟩)` (`operational_subalgebra_widening_lowers_burden`):**
   Take `A₀ := localSubalgebra I J` with multiplicity block `|J α₀| = 2` (`Bool`), `B := commutantElem I J α₀ ...` (`pauliX` inside `J α₀`, so `B ∈ A₀' \ A₀`), and `A₁ := A₀ ⊔ StarAlgebra.adjoin ℂ {B}` (with explicit carrier `Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ)`):
   - Define `subalgebraHeadroom A (states : List (DensityState _)) (remedies : List Rem)` (`V_A^{wc}`) as the **worst-case positive-probability outcome debit** over `A`-measurable finite POVMs (`∀ k, E k ∈ A`, `∑ k, E k = 1`, `IsPosSemidef (E k)`) and response maps `resp : outcome → Rem`:
     $$V_A^{\mathrm{wc}} := \min_{(E, \mathrm{resp})}\; \max_{\rho \in \mathrm{states}}\; \max_{\{k : 0 < (\mathrm{Tr}(E_k \rho)).re\}} \mathrm{remDebit}(\rho, \mathrm{resp}\; k).$$
   - Take pure states `ρ₊` (`|+⟩⟨+|` in `J α₀`) and `ρ₋` (`|−⟩⟨−|` in `J α₀`) with opposite remedies (`0` vs `d > 0`). Prove `E_{A₀} ρ₊ = E_{A₀} ρ₋`, so every `A₀`-measurable POVM gives identical positive-probability outcomes on `ρ₊` and `ρ₋`, forcing **`V_{A₀}^{wc} = d > 0`**, while orthogonal projections `P₊, P₋ ∈ A₁` give **`V_{A₁}^{wc} = 0`**!
   - Defining `ifaceDraw_L3 A` explicitly from block dimension + disturbance, derive **`V_{A₁}^{wc} + ifaceDraw_L3 A₁ < V_{A₀}^{wc} + ifaceDraw_L3 A₀`** whenever `Δiface < d`!
   - **L3 → L1 Commutative Reduction (`commutative_subalgebra_reduces_to_partition`):** Restricting to **sector-pure diagonal point-mass states** `diagPure : Λ → DensityState (SectorIdx (fun _ => Unit) J)` (`edgeLaw (diagPure λ) = diracDist λ`, `I α = Unit`), `V_A^{wc}` on `[diagPure λ | λ ∈ Λ]` equals the maximum over occupied sectors of L1 singleton-fiber `fiberHeadroom` over `Λ` with `0` disturbance!
2. **State-Independent Compatible-Set Disturbance (`luders_disturbance_enters_ifaceDraw`):**
   Given `(P : κ → Matrix n n ℂ)` (`hP : IsOrthoProjFamily P`), `(M : Matrix n n ℂ)` (`hM : QuantumOperatorLayer.IsHermitian M`), compatible finite state list `compat : List (DensityState n)`, and `scale : ℕ`, define:
   `maxDisturbDraw P hP M compat scale := foldMax compat (fun ρ => Nat.ceil ((scale : ℝ) * |(M * (ludersChannel P hP).apply ρ.mat - M * ρ.mat).trace.re|))`,
   and include `maxDisturbDraw` inside `ifaceDraw_L3`. By `QuantumOperatorLayer.luders_nondisturb_iff_commute` (no `[Nonempty n]` needed): if `∀ k, P k * M = M * P k`, `maxDisturbDraw = 0`; when `plusState ∈ compat` with `pauliZProj` and `pauliX`, `scale ≤ maxDisturbDraw`!

---

## 4. Concrete Falsifiers & Verified `C1–C4` Arithmetic

| # | Countermodel | Verified Exact Numbers (Stage-1 Spec; Lean Formalization Begins in Stage 2) |
|---|---|---|
| **C1** | **Coarse / Viable / Fine Sandwich (`Fin 3`)** | Rows `(1,5),(1,5),(5,1)`, `floor = 1`, `R = 4`, `renewal ≥ 2` on matching action, `ifaceDraw = (0, 1, 4)` for `|O| = (1, 2, 3)`. Pre-renewal `floor + V_O + ifaceDraw`: coarse = `6 > 4`; intermediate = `3 ≤ 4`; fine = `6 > 4`. |
| **C2** | **Floor-Aware Gate (`res = 6` vs `5` vs `4`)** | `floor = 1`, `probeDraw = 2`, `ifaceDraw(O') = 2`, `V_{O'} = 1` (package `= 5`), post-switch renewal `= 3 ≥ 2 + 1`. At `R = 6`: `1 + 5 ≤ 6` (survives at `1 ≥ floor`). At `R = 5`: naive `5 ≤ 5` accepted and hit `0 < 1`, whereas floor-aware `1 + 5 > 5` rejects (prevents mid-step breach; no safe action remains at `5`). At `R = 4`: `probeDraw` alone leaves `2`, full package `6 > 4` fails. |
| **C3** | **Duplicate vs. Complementary & Shared-Reserve Gates** | (a) `O₁` (`V₁ = 1, ifaceDraw = 1 → 2`) + duplicate `O_dup` (`coordDraw = 1, jointFiberGain = 0`): burden `2 → 3`. (b) Renewal-first `SharedPoolProcess` (`floor = 2 > 0`, `R₀ = 5, Y = 3, d₁ = 2 ≤ Y, d₂ = 2, c₂ = 0`): uncond = `5,4,3,2,1` (`< 2` at `t = 4`); headroom-only gate = `5,4,3,2,3,2,…` (oscillates at `floor`); strict non-drain gate (`∧ d₂ ≤ c₂`) rejects immediately (`5,6,…`). |
| **C4** | **2-World 5-Step Wall, 2-Phase Wall & Pauli Disturbance** | (a) Unified `renewal = 0`, `R₀ = 6, floor = 1`, `ifaceDraw = 0`, one-time `probeDraw = 1`: every exteroceptive 5-step policy fails on one world (`≤ 0 < 1`), whereas `closedLoopStep` probes at `t = 0` (`1 + 1 + 0 + 0 ≤ 6`) and holds `R_t = 5 ≥ 1` in both worlds for all `t ≥ 1`. (b) Phase-coupled plant (`R₀ = 4`, phase-0 `renewal = 3`, phase-1 rows `(0,5),(5,0)` with safe `renewal = 4` / wrong `0`, `ifaceDraw = 0` iff `|O| ≤ 2` else `4`, `O₀ := {p0}|{p1a,p1b}`): fixed `O₀` drains `7 → 2 → 0 < 1` by `t = 3`; fixed `O_fine` fails `1 + 4 > 4` at `t = 0`; `closedLoopStep` with `Inv` (`4`/`7`/`6`) survives (`1 + 1 + 0 + 4 = 6 ≤ 7` at `t = 1`, post-step `R₂ = 6`). (c) `(pauliZProj, pauliX)` on `plusState`: shift `= 1`, `scale ≤ maxDisturbDraw`. |

---

## 5. Cross-Model Adversarial Audit Log & Disposition (Astra + Claude Opus)

- **Round 1 (`cx -m astra -e xhigh` `FAIL` [7 P0, 8 P1, 3 P2]; `claude -p --model opus` `REQUEST_CHANGES` [5 P0, 14 P1, 7 P2]):** Flagged missing L1 transition/renewal/floor in cone, greedy XOR non-convergence to "coarsest congruence", `.inf` strictness, `floor = 0` collapse, free `V₀, V₁` in L3, `+ c₀` FEP non-connection, offline `xs` access, broken 5-`..` links, and banned-word list grep trap.
- **Round 2 (`cx -r ... -e high` `FAIL` [4 remaining P0, 4 P1]; `claude -p --model opus` `REQUEST_CHANGES` [2 remaining P0, 8 P1, 6 P2]):** Confirmed repairs to `.inf`/`ExtLt`, `hRefCoarse`, `0 < floor`, `FreeEnergyReals` KL-evidence equivalence, `C1–C3` arithmetic, and 6-`..` links; flagged inductive closed-loop renewal sufficiency, `compatible hist` terminality & proper-split check, `τ = 0` `inf_q` vs `sup_q`, L3 `(|+⟩, I/2)` indistinguishability, and `C4` policy assumptions.
- **Round 3 (`cx -r ... -e high` `FAIL` [2 remaining P0, 2 P1]; `claude -p --model opus` `REQUEST_CHANGES` [0 remaining P0, 5 P1, 4 P2]):** Opus cleared both Round-2 P0s; both models flagged final items addressed in v4 (`splitsTaken ≤ N` across all `t`, L3 `V_A^{wc}` worst-outcome objective, `floor ≤ R₀` + `d₁ ≤ Y`, `Fin 3 → Fin 2` contraction, 5-step pigeonhole Tier A, phase-1 Tier B).
- **Round 4 (`cx -r ... -e high` `FAIL` [1 P0, 1 P1]; `claude -p --model opus` `REQUEST_CHANGES` [0 P0, 5 P1, 4 P2, + 2 falsifier catches]):** Addressed in v5 (`compatible := fiber xs O (latestObsClass hist)`, `fallback` arity, `SafeConfigSet` current-fiber & history consistency, `renewal = 0` in `C4(a)`, `diagPure` sector restriction, `ONE-PAGE` tag & wording fixes).
- **Round 5 (`cx -r ... -e high` `FAIL` [1 P1]; `claude -p --model opus` `REQUEST_CHANGES` [0 P0, 1 P1, 5 P2]):** Astra cleared `SafeConfigSet`, `compatible`, receipt updates, and `diagPure`; Opus cleared `compatible`, `fallback`, `SafeConfigSet` bridge, tags, §5 phrasing, shared-pool gates, and `C3`/`C4(b)`. Remaining items addressed in **v6**:
  1. *(Opus P1)* Parameterized `InductiveRenewSafe` by an explicit inductive invariant `Inv ⊆ SafeConfigSet` (so Tier B holds via phase-dependent reserve bounds without admitting `res = 1` at phase 0).
  2. *(Astra P1, Opus P2-2)* Aligned `C4(a)` Tier A to `closedLoopStep` (`selectProbe` admits the one-time `probeDraw = 1` split immediately at `t = 0`, leaving `R_t = 5 ≥ 1` in both worlds for all `t ≥ 1`).
  3. *(Astra P0-4 precision, Opus P2-1,3,4,5)* Stated `V_A^{wc}` on `[diagPure λ]` equals the maximum of L1 singleton-fiber `fiberHeadroom`; replaced the trivial `hist₁ = hist₂` conjunct with explicit `two_runs_same_post_history_agree`; pinned `ifaceDraw` + fixed-`O₀` phase-1 failure trace in Tier B; added `splitBy` refinement to `:79` and empty-history defaults to `latestObsClass`/`resLB`.
- **Round 6 (`cx -r ... -e high` `FAIL` [1 P1]; `claude -p --model opus` `REQUEST_CHANGES` [1 P1, 2 P2]):** Both models cleared `C4(a)`, `diagPure`, `Inv` bridge structure, and `C3`/`C4` arithmetic, catching one shared P1 in Tier B (`O₀` needed `{p0} | {p1a, p1b}` with `ifaceDraw ≤ 2` = `0`, `Inv` bounds `4`/`7`/`6`) plus Opus's `executedAction` signature and wrong-action `renewal = 0` trace (`7 → 2 → 0`). Addressed in v7.
- **Round 7 (`cx -r ... -e high` `FAIL` [1 P1]; `claude -p --model opus` **`PASS`** [0 P0/P1, 1 P2 + 2 nits]):** Opus passed v7; both models flagged pinning `next p0 a₀ = p1b` + phase-1 self-loops + `infeasible p0 a₁ = true` in Tier B, and Astra flagged explicitly pairing `(phase, O)` in the 3-case `Inv` definition (`(p0, O₀, 4) ∨ (phase 1, O₀, 7) ∨ (phase 1, O_fine, 6)`). Resolved in **v8**.
- **Round 8 (`cx -r ... -e high`):** **`PASS`** (Astra verified `pickMin` tie-break + `4 → 7 → 2 → 0` reachability, and inductive 3-case `Inv` preservation `4 → 7 → 6 → 6` in Lean `4.30.0-rc2`; Stage 1 cleared for Stage 2 by both Astra and Claude Opus).
