import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Viability

/-!
# Multi-Channel Conjunctive Viability, Anti-Scalarity & Metabolic Budget (`ProtoValenceGenesis.MultiChannelAndBudget`)

Part 2 of `PV1` (`0` axioms `[]`, `0` `propext`, `0` `Classical.choice`, `0` `sorry`, `0` warnings).
Formalizes why two non-substitutable survival channels induce an endogenous strict partial order
that refutes every scalar utility and total preorder, and why controller metabolic overhead
forces a compressed proto-valence sweet spot:

1. **Conjunctive Two-Channel Viability & `ChannelDominates`:**
   `TwoChannelViable fl s := fl.floor₁ ≤ s.r₁ ∧ fl.floor₂ ≤ s.r₂` (e.g. water vs. energy).
   Strict survival dominance `ChannelDominates sys a b` is irreflexive, asymmetric, and
   transitive, with incomparable complementary actions `drinkWater` and `eatFood`
   (`conjunctive_viability_pullback_strictly_partial`).
2. **Anti-Scalarity via Kernel Mother Theorems:**
   Directly invokes `Becoming.Kernel.Enriched.total_refutes_crossed_relations` (and
   `Becoming.Kernel.Enriched.monotone_scalar_collapse`) to refute every `TotalPreorder` and
   every scalar utility `u : Action → Nat` across crossed shortage contexts
   (`conjunctive_viability_refutes_scalar_utility`,
   `conjunctive_viability_monotone_aggregator_collapse`).
3. **Deliberation Metabolic Starvation:**
   Any controller whose metabolic cost `ctrlCost` pushes `basalCost + ctrlCost` strictly above
   `maxGain` on the same energy reserve exits `viable` in finite steps (`≤ r₀ + 1`) and leaves
   `Becoming.Viability.Kernel` (`full_deliberation_starves_own_reserve`).
4. **Compressed Proto-Valence Sweet Spot:**
   On the same concrete `SpotState` physics with `Becoming.Viability.Certificate`, myopic reflex
   (`c = 0`) dies at a delayed dry cliff, full deliberation (`c = 3`) starves its own reserve,
   and the low-cost compressed proto-valence router (`c = 1`) remains inside
   `Becoming.Viability.Kernel` forever (`compressed_proto_valence_metabolic_sweet_spot`).

## Scope & Limitations (Rule 2)

- **Proved here:** Discrete 2-channel conjunctive order theory, anti-scalarity via
  `Becoming.Kernel.Enriched`, finite-horizon reserve depletion under `maxGain < basalCost + ctrlCost`,
  and an explicit 3-way `SpotState` separation witness.
- **Not proved & failure walls:** Does not establish empirical metabolic costs of biological or
  neural controllers, nor does it address cue-decoupled wireheading (formalized in
  `ValenceAlienationDuality`).
-/

namespace ProtoValenceGenesis.MultiChannelAndBudget

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched

/-! ## 1. Two-Channel Conjunctive Viability & Strict Partial Order `ChannelDominates` -/

/-- Two non-substitutable resource channels `(r₁, r₂)` (e.g., water and energy). -/
structure TwoChannelState where
  r₁ : Nat
  r₂ : Nat

/-- Conjunctive viability floors `(floor₁, floor₂)`. -/
structure TwoChannelFloor where
  floor₁ : Nat
  floor₂ : Nat

/-- Conjunctive viability: BOTH channels must simultaneously meet their floors. -/
def TwoChannelViable (fl : TwoChannelFloor) (s : TwoChannelState) : Prop :=
  fl.floor₁ ≤ s.r₁ ∧ fl.floor₂ ≤ s.r₂

/-- Action system updating two-channel states from a context `ctx`. -/
structure ChannelSystem (Action : Type) where
  fl : TwoChannelFloor
  apply : TwoChannelState → Action → TwoChannelState

/-- Action `a` survives context `ctx` when `sys.apply ctx a` meets both channel floors. -/
def Survives {Action : Type} (sys : ChannelSystem Action) (ctx : TwoChannelState) (a : Action) :
    Prop :=
  TwoChannelViable sys.fl (sys.apply ctx a)

/-- **Endogenous Multi-Context Survival Dominance (`ChannelDominates`):**
Action `a` strictly dominates `b` when `a` survives every context that `b` survives
(`Becoming.Kernel.Modal.ContextDominates (Survives sys) b a`) and `a` strictly survives at
least one context where `b` fails. -/
def ChannelDominates {Action : Type} (sys : ChannelSystem Action) (a b : Action) : Prop :=
  Becoming.Kernel.Modal.ContextDominates (Survives sys) b a ∧
  ∃ ctx : TwoChannelState, Survives sys ctx a ∧ ¬ Survives sys ctx b

/-- `ChannelDominates` is irreflexive on every `ChannelSystem`. -/
theorem channelDominates_irrefl {Action : Type} (sys : ChannelSystem Action) (a : Action) :
    ¬ ChannelDominates sys a a := by
  intro hDom
  match hDom.2 with
  | ⟨_, hSurv, hNotSurv⟩ => exact hNotSurv hSurv

/-- `ChannelDominates` is asymmetric on every `ChannelSystem`. -/
theorem channelDominates_asymm {Action : Type} (sys : ChannelSystem Action) {a b : Action}
    (hab : ChannelDominates sys a b) : ¬ ChannelDominates sys b a := by
  intro hba
  match hab.2 with
  | ⟨ctx, hA, hNotB⟩ => exact hNotB (hba.1 ctx hA)

/-- `ChannelDominates` is transitive on every `ChannelSystem`. -/
theorem channelDominates_trans {Action : Type} (sys : ChannelSystem Action) {a b c : Action}
    (hab : ChannelDominates sys a b) (hbc : ChannelDominates sys b c) :
    ChannelDominates sys a c := by
  have hWeak : Becoming.Kernel.Modal.ContextDominates (Survives sys) c a :=
    fun ctx hC => hab.1 ctx (hbc.1 ctx hC)
  have hStrict : ∃ ctx : TwoChannelState, Survives sys ctx a ∧ ¬ Survives sys ctx c := by
    match hab.2 with
    | ⟨ctx, hA, hNotB⟩ =>
      exact ⟨ctx, hA, fun hC => hNotB (hbc.1 ctx hC)⟩
  exact ⟨hWeak, hStrict⟩

/-- Actions in the concrete two-channel water/energy world. -/
inductive TwoChannelAct where
  | drinkWater
  | eatFood
  | idle

/-- Concrete two-channel action system with floors `(2, 2)`. -/
def twoChannelSys : ChannelSystem TwoChannelAct where
  fl := ⟨2, 2⟩
  apply ctx a :=
    match a with
    | .drinkWater => ⟨ctx.r₁ + 2, ctx.r₂⟩
    | .eatFood => ⟨ctx.r₁, ctx.r₂ + 2⟩
    | .idle => ctx

/-- Water shortage context `(0, 2)`: water depleted, energy at floor. -/
def waterShortCtx : TwoChannelState := ⟨0, 2⟩

/-- Energy shortage context `(2, 0)`: water at floor, energy depleted. -/
def energyShortCtx : TwoChannelState := ⟨2, 0⟩

/-- Helper: `drinkWater` survives `waterShortCtx` and fails `energyShortCtx`. -/
theorem drinkWater_crossed :
    Survives twoChannelSys waterShortCtx .drinkWater ∧
    ¬ Survives twoChannelSys energyShortCtx .drinkWater := by
  have hOk : Survives twoChannelSys waterShortCtx .drinkWater :=
    ⟨Nat.le_refl 2, Nat.le_refl 2⟩
  have hFail : ¬ Survives twoChannelSys energyShortCtx .drinkWater :=
    fun ⟨_, hE⟩ => Nat.not_succ_le_zero 1 hE
  exact ⟨hOk, hFail⟩

/-- Helper: `eatFood` survives `energyShortCtx` and fails `waterShortCtx`. -/
theorem eatFood_crossed :
    Survives twoChannelSys energyShortCtx .eatFood ∧
    ¬ Survives twoChannelSys waterShortCtx .eatFood := by
  have hOk : Survives twoChannelSys energyShortCtx .eatFood :=
    ⟨Nat.le_refl 2, Nat.le_refl 2⟩
  have hFail : ¬ Survives twoChannelSys waterShortCtx .eatFood :=
    fun ⟨hW, _⟩ => Nat.not_succ_le_zero 1 hW
  exact ⟨hOk, hFail⟩

/-- **Strict Partial Order Pullback (`conjunctive_viability_pullback_strictly_partial`):**
`ChannelDominates` is universally irreflexive, asymmetric, and transitive, and on `twoChannelSys`
the complementary actions `drinkWater` and `eatFood` are strictly incomparable while `drinkWater`
strictly dominates `idle`. -/
theorem conjunctive_viability_pullback_strictly_partial :
    (∀ (Action : Type) (sys : ChannelSystem Action) (a : Action), ¬ ChannelDominates sys a a) ∧
    (∀ (Action : Type) (sys : ChannelSystem Action) (a b : Action),
      ChannelDominates sys a b → ¬ ChannelDominates sys b a) ∧
    (∀ (Action : Type) (sys : ChannelSystem Action) (a b c : Action),
      ChannelDominates sys a b → ChannelDominates sys b c → ChannelDominates sys a c) ∧
    (¬ ChannelDominates twoChannelSys .drinkWater .eatFood ∧
     ¬ ChannelDominates twoChannelSys .eatFood .drinkWater ∧
     ChannelDominates twoChannelSys .drinkWater .idle) := by
  have hIrrefl : ∀ (Action : Type) (sys : ChannelSystem Action) (a : Action),
      ¬ ChannelDominates sys a a :=
    fun _ sys a => channelDominates_irrefl sys a
  have hAsymm : ∀ (Action : Type) (sys : ChannelSystem Action) (a b : Action),
      ChannelDominates sys a b → ¬ ChannelDominates sys b a :=
    fun _ sys _ _ h => channelDominates_asymm sys h
  have hTrans : ∀ (Action : Type) (sys : ChannelSystem Action) (a b c : Action),
      ChannelDominates sys a b → ChannelDominates sys b c → ChannelDominates sys a c :=
    fun _ sys _ _ _ h1 h2 => channelDominates_trans sys h1 h2
  have hIncomp1 : ¬ ChannelDominates twoChannelSys .drinkWater .eatFood :=
    fun hDom => drinkWater_crossed.2 (hDom.1 energyShortCtx eatFood_crossed.1)
  have hIncomp2 : ¬ ChannelDominates twoChannelSys .eatFood .drinkWater :=
    fun hDom => eatFood_crossed.2 (hDom.1 waterShortCtx drinkWater_crossed.1)
  have hDomIdle : ChannelDominates twoChannelSys .drinkWater .idle := by
    have hWeak : Becoming.Kernel.Modal.ContextDominates (Survives twoChannelSys) .idle .drinkWater :=
      fun ctx ⟨hW, hE⟩ => ⟨Nat.le_trans hW (Nat.le_add_right ctx.r₁ 2), hE⟩
    have hIdleFail : ¬ Survives twoChannelSys waterShortCtx .idle :=
      fun ⟨hW, _⟩ => Nat.not_succ_le_zero 1 hW
    exact ⟨hWeak, ⟨waterShortCtx, drinkWater_crossed.1, hIdleFail⟩⟩
  exact ⟨hIrrefl, hAsymm, hTrans, ⟨hIncomp1, hIncomp2, hDomIdle⟩⟩

/-! ## 2. Anti-Scalarity via `Becoming.Kernel.Enriched` -/

/-- General crossed-shortage anti-ranking theorem invoking
`Becoming.Kernel.Enriched.total_refutes_crossed_relations`. -/
theorem crossed_shortage_refutes_total_and_utility {Action : Type}
    (sys : ChannelSystem Action) {c₁ c₂ : TwoChannelState} {a₁ a₂ : Action}
    (h11 : Survives sys c₁ a₁) (h12 : ¬ Survives sys c₁ a₂)
    (h22 : Survives sys c₂ a₂) (h21 : ¬ Survives sys c₂ a₁) :
    (∀ P : TotalPreorder Action, ¬ SafeOrder (Survives sys) P.le) ∧
    (∀ u : Action → Nat,
      ¬ (∀ x y, u x ≤ u y → ∀ ctx, Survives sys ctx x → Survives sys ctx y)) ∧
    (∀ u : Action → Nat,
      ¬ (∀ ctx a b, Survives sys ctx a → ¬ Survives sys ctx b → u b < u a)) := by
  have hNoPre : ∀ P : TotalPreorder Action, ¬ SafeOrder (Survives sys) P.le :=
    fun P => total_refutes_crossed_relations (Survives sys) P.le P.total h11 h12 h22 h21
  have hNoSafeU : ∀ u : Action → Nat,
      ¬ (∀ x y, u x ≤ u y → ∀ ctx, Survives sys ctx x → Survives sys ctx y) :=
    fun u => total_refutes_crossed_relations (Survives sys) (fun x y => u x ≤ u y)
      (fun x y => Nat.le_total (u x) (u y)) h11 h12 h22 h21
  have hNoStrictU : ∀ u : Action → Nat,
      ¬ (∀ ctx a b, Survives sys ctx a → ¬ Survives sys ctx b → u b < u a) :=
    fun u hStrict =>
      Nat.lt_irrefl (u a₁) (Nat.lt_trans (hStrict c₂ a₂ a₁ h22 h21) (hStrict c₁ a₁ a₂ h11 h12))
  exact ⟨hNoPre, hNoSafeU, hNoStrictU⟩

/-- **Anti-Scalarity Theorem (`conjunctive_viability_refutes_scalar_utility`):**
Across crossed water/energy shortage contexts in `twoChannelSys`, NO `TotalPreorder` on
`TwoChannelAct` is `SafeOrder`, and NO scalar utility `u : TwoChannelAct → Nat` either preserves
survival or strictly ranks surviving actions above failing actions across contexts. -/
theorem conjunctive_viability_refutes_scalar_utility :
    (∀ P : TotalPreorder TwoChannelAct, ¬ SafeOrder (Survives twoChannelSys) P.le) ∧
    (∀ u : TwoChannelAct → Nat,
      ¬ (∀ x y, u x ≤ u y → ∀ ctx, Survives twoChannelSys ctx x → Survives twoChannelSys ctx y)) ∧
    (∀ u : TwoChannelAct → Nat,
      ¬ (∀ ctx a b, Survives twoChannelSys ctx a → ¬ Survives twoChannelSys ctx b → u b < u a)) :=
  crossed_shortage_refutes_total_and_utility twoChannelSys
    drinkWater_crossed.1 eatFood_crossed.2 eatFood_crossed.1 drinkWater_crossed.2

/-- Paired two-step action viability from depleted `(0, 0)`: `a` then `b` survives iff the
combined additions meet `twoChannelSys.fl`. -/
def pairViableFromDepleted (a b : TwoChannelAct) : Prop :=
  TwoChannelViable twoChannelSys.fl
    (twoChannelSys.apply (twoChannelSys.apply ⟨0, 0⟩ a) b)

/-- **Monotone Aggregator Collapse (`conjunctive_viability_monotone_aggregator_collapse`):**
Directly invokes `Becoming.Kernel.Enriched.monotone_scalar_collapse`: since `(drinkWater, eatFood)`
succeeds from `(0, 0)` while clones `(drinkWater, drinkWater)` and `(eatFood, eatFood)` fail,
no total-preorder scalar score `J : TwoChannelAct → V` with an upward-closed binary certificate
`Cert` can be sound and complete for paired survival. -/
theorem conjunctive_viability_monotone_aggregator_collapse {V : Type}
    (P : TotalPreorder V) (J : TwoChannelAct → V)
    (Cert : V → V → Prop) (hUp : UpwardClosed P Cert) :
    ¬ ((∀ x y, pairViableFromDepleted x y → Cert (J x) (J y)) ∧
       (∀ x y, Cert (J x) (J y) → pairViableFromDepleted x y)) := by
  have hPair : pairViableFromDepleted .drinkWater .eatFood :=
    ⟨Nat.le_refl 2, Nat.le_refl 2⟩
  have hCloneW : ¬ pairViableFromDepleted .drinkWater .drinkWater :=
    fun ⟨_, hE⟩ => Nat.not_succ_le_zero 1 hE
  have hCloneE : ¬ pairViableFromDepleted .eatFood .eatFood :=
    fun ⟨hW, _⟩ => Nat.not_succ_le_zero 1 hW
  exact monotone_scalar_collapse P pairViableFromDepleted hPair hCloneW hCloneE J Cert hUp

/-! ## 3. Full Deliberation Starves Its Own Reserve -/

/-- A reserve-coupled dynamical model where controller metabolic overhead `ctrlCost` is deducted
from the same reserve `reserve : S → Nat` that determines viability (`floor ≤ reserve s`). -/
structure BudgetModel (S A : Type) where
  reserve : S → Nat
  viable : S → Prop
  floor : Nat
  viable_implies_floor : ∀ s, viable s → floor ≤ reserve s
  floor_pos : 1 ≤ floor
  step : S → A → S
  maxGain : Nat
  basalCost : Nat
  ctrlCost : Nat
  reserve_bound : ∀ s a, reserve (step s a) ≤ reserve s + maxGain - (basalCost + ctrlCost)

/-- Process induced by a `BudgetModel`. -/
def budgetProcess {S A : Type} (M : BudgetModel S A) : Generative.Process S A :=
  ⟨fun s a t => t = M.step s a⟩

/-- Constant-action iteration reaches `iterMap` in `budgetProcess M`. -/
theorem reach_budgetProcess_iterMap {S A : Type} (M : BudgetModel S A) (a₀ : A) :
    ∀ (k : Nat) (s₀ : S),
      Becoming.Reach (budgetProcess M) s₀ (Becoming.Viability.iterMap (fun s => M.step s a₀) k s₀)
  | 0, s₀ => ⟨[], .nil s₀⟩
  | k + 1, s₀ =>
    match reach_budgetProcess_iterMap M a₀ k (M.step s₀ a₀) with
    | ⟨ws, tr⟩ => ⟨a₀ :: ws, .cons rfl tr⟩

/-- One-step deficit lemma: when `maxGain + 1 ≤ basalCost + ctrlCost`, every step either drops
strictly below `M.floor` or strictly decreases `reserve` by at least `1`. -/
theorem budget_step_drops {S A : Type} (M : BudgetModel S A)
    (hOver : M.maxGain + 1 ≤ M.basalCost + M.ctrlCost) (s : S) (a : A) :
    M.reserve (M.step s a) < M.floor ∨ M.reserve (M.step s a) + 1 ≤ M.reserve s := by
  have hB := M.reserve_bound s a
  match Nat.lt_or_ge (M.reserve s + M.maxGain) (M.basalCost + M.ctrlCost) with
  | .inl hLt =>
    have hZero : M.reserve s + M.maxGain - (M.basalCost + M.ctrlCost) = 0 :=
      Becoming.sub_eq_zero_of_le (Nat.le_of_lt hLt)
    have hR0 : M.reserve (M.step s a) = 0 :=
      Nat.eq_zero_of_le_zero (hZero ▸ hB)
    exact .inl (hR0.symm ▸ M.floor_pos)
  | .inr hGe =>
    let d := M.reserve s + M.maxGain - (M.basalCost + M.ctrlCost)
    have hSum : d + (M.basalCost + M.ctrlCost) = M.reserve s + M.maxGain :=
      (Nat.add_comm d (M.basalCost + M.ctrlCost)).trans (Becoming.add_sub_of_le hGe)
    have hEq1 : (d + 1) + M.maxGain = d + (M.maxGain + 1) :=
      (Nat.add_assoc d 1 M.maxGain).trans (congrArg (d + ·) (Nat.add_comm 1 M.maxGain))
    have hLe1 : (d + 1) + M.maxGain ≤ M.reserve s + M.maxGain :=
      hEq1.symm ▸ (hSum ▸ Nat.add_le_add_left hOver d)
    have hD : d + 1 ≤ M.reserve s :=
      Becoming.le_of_add_le_add_right M.maxGain hLe1
    exact .inr (Nat.le_trans (Nat.add_le_add_right hB 1) hD)

/-- Finite-horizon depletion induction along any run of `budgetProcess M`. -/
theorem budget_run_horizon_bound {S A : Type} (M : BudgetModel S A)
    (hOver : M.maxGain + 1 ≤ M.basalCost + M.ctrlCost)
    (r : Becoming.Run (budgetProcess M)) :
    ∀ n : Nat,
      (∃ k, k ≤ n ∧ M.reserve (r.state k) < M.floor) ∨
      M.reserve (r.state n) + n ≤ M.reserve (r.state 0)
  | 0 => .inr (Nat.le_refl (M.reserve (r.state 0)))
  | n + 1 => by
    match budget_run_horizon_bound M hOver r n with
    | .inl ⟨k, hk, hLt⟩ =>
      exact .inl ⟨k, Nat.le_trans hk (Nat.le_succ n), hLt⟩
    | .inr hLe =>
      have hStepEq : r.state (n + 1) = M.step (r.state n) (r.act n) := r.step n
      match budget_step_drops M hOver (r.state n) (r.act n) with
      | .inl hLt =>
        exact .inl ⟨n + 1, Nat.le_refl (n + 1), hStepEq.symm ▸ hLt⟩
      | .inr hDrop =>
        have hDrop' : M.reserve (r.state (n + 1)) + 1 ≤ M.reserve (r.state n) :=
          hStepEq.symm ▸ hDrop
        have hAssoc : M.reserve (r.state (n + 1)) + (n + 1) =
            (M.reserve (r.state (n + 1)) + 1) + n :=
          (Nat.add_assoc (M.reserve (r.state (n + 1))) n 1).symm.trans
            (Nat.add_right_comm (M.reserve (r.state (n + 1))) n 1)
        have hLeNext : M.reserve (r.state (n + 1)) + (n + 1) ≤ M.reserve (r.state 0) :=
          Nat.le_trans (hAssoc ▸ Nat.add_le_add_right hDrop' n) hLe
        exact .inr hLeNext

/-- **Full Deliberation Starves Its Own Reserve (`full_deliberation_starves_own_reserve`):**
Whenever controller overhead `M.ctrlCost` causes `M.maxGain + 1 ≤ M.basalCost + M.ctrlCost`
on the same reserve, EVERY run `r` of `budgetProcess M` exits `M.viable` within at most
`M.reserve (r.state 0) + 1` steps (and given any action `a₀`, `s₀` lies outside
`Becoming.Viability.Kernel (budgetProcess M) M.viable s₀`). -/
theorem full_deliberation_starves_own_reserve {S A : Type} (M : BudgetModel S A)
    (hOver : M.maxGain + 1 ≤ M.basalCost + M.ctrlCost) :
    (∀ r : Becoming.Run (budgetProcess M),
      ∃ k, k ≤ M.reserve (r.state 0) + 1 ∧ ¬ M.viable (r.state k)) ∧
    (A → ∀ s₀ : S, ¬ Becoming.Viability.Kernel (budgetProcess M) M.viable s₀) := by
  have hRuns : ∀ r : Becoming.Run (budgetProcess M),
      ∃ k, k ≤ M.reserve (r.state 0) + 1 ∧ ¬ M.viable (r.state k) := by
    intro r
    let r₀ := M.reserve (r.state 0)
    match budget_run_horizon_bound M hOver r (r₀ + 1) with
    | .inl ⟨k, hk, hLt⟩ =>
      exact ⟨k, hk, fun hV => Nat.not_le_of_lt hLt (M.viable_implies_floor (r.state k) hV)⟩
    | .inr hLe =>
      have hContr : r₀ + 1 ≤ r₀ := Nat.le_trans (Nat.le_add_left (r₀ + 1) _) hLe
      exact absurd hContr (Nat.not_succ_le_self r₀)
  have hNotKernel : A → ∀ s₀ : S,
      ¬ Becoming.Viability.Kernel (budgetProcess M) M.viable s₀ := by
    intro a₀ s₀ hKernel
    let r : Becoming.Run (budgetProcess M) :=
      { state := fun k => Becoming.Viability.iterMap (fun s => M.step s a₀) k s₀
        act := fun _ => a₀
        step := fun k => Becoming.Viability.iterMap_succ_apply (fun s => M.step s a₀) k s₀ }
    match hRuns r with
    | ⟨k, _, hDead⟩ =>
      exact hDead (hKernel (r.state k) (reach_budgetProcess_iterMap M a₀ k s₀))
  exact ⟨hRuns, hNotKernel⟩

/-! ## 4. Concrete Metabolic Sweet Spot Witness -/

/-- State of the concrete reserve-coupled delayed-cliff world: water channel, energy channel,
and countdown `horizon` (`2 → 1 → 0 → 2`, where `0` is a dry-spell cliff). -/
structure SpotState where
  water : Nat
  energy : Nat
  horizon : Nat

/-- Actions in the delayed-cliff world. -/
inductive SpotAct where
  | drink
  | eat

/-- Conjunctive two-channel viability guard for `SpotState`. -/
def spotViable (s : SpotState) : Prop :=
  1 ≤ s.water ∧ 1 ≤ s.energy

/-- Cyclic cliff countdown (`2 → 1 → 0 → 2`). -/
def nextHorizon : Nat → Nat
  | 0 => 2
  | n + 1 => n

/-- Shared world transition parameterized ONLY by the controller's metabolic cost `cCtrl`,
deducted from `s.energy`. -/
def spotStep (cCtrl : Nat) (s : SpotState) (a : SpotAct) : SpotState :=
  match a with
  | .drink =>
    let wGain := if Nat.ble 1 s.horizon then 2 else 0
    ⟨s.water + wGain - 1, s.energy + 2 - (1 + cCtrl), nextHorizon s.horizon⟩
  | .eat =>
    ⟨s.water - 1, s.energy + 3 - (1 + cCtrl), nextHorizon s.horizon⟩

/-- Controlled process for any policy `ctrl : SpotState → SpotAct` at compute cost `cCtrl`. -/
def spotControlledProcess (ctrl : SpotState → SpotAct) (cCtrl : Nat) :
    Generative.Process SpotState Unit :=
  Becoming.detProcess (fun s => spotStep cCtrl s (ctrl s))

/-- Shared initial state right before the delayed dry cliff (`horizon = 1`). -/
def spotInit : SpotState := ⟨2, 4, 1⟩

/-- **Myopic L3 Reflex (`reflexRouter`, `c = 0`):** drinks only when `water < 2`, otherwise eats. -/
def reflexRouter (s : SpotState) : SpotAct :=
  if Nat.blt s.water 2 then .drink else .eat

/-- **Compressed L4 Proto-Valence Router (`pvRouter`, `c = 1`):** tracks both channel headroom
(`water < 3`) and the anticipatory horizon cue (`1 ≤ horizon`). -/
def pvRouter (s : SpotState) : SpotAct :=
  if Nat.ble 1 s.horizon then
    if Nat.blt s.water 3 then .drink else .eat
  else
    .eat

/-- Invariant certificate region for `pvRouter` (`c = 1`). -/
def spotCert (s : SpotState) : Prop :=
  (s.horizon = 0 → 2 ≤ s.water) ∧
  (1 ≤ s.horizon → 1 ≤ s.water) ∧
  1 ≤ s.energy ∧
  s.horizon ≤ 2

/-- Closed-loop step under `pvRouter` (`c = 1`) preserves `spotCert`. -/
theorem pvRouter_preserves_spotCert :
    ∀ s : SpotState, spotCert s → spotCert (spotStep 1 s (pvRouter s))
  | ⟨w, e, 0⟩, hs =>
    have hW2 : 2 ≤ w := hs.1 rfl
    have hNextW : 1 ≤ w - 1 := Nat.sub_le_sub_right hW2 1
    have hNextE : 1 ≤ e + 3 - (1 + 1) :=
      Nat.le_trans hs.2.2.1 (Nat.le_add_right e 1)
    ⟨fun h => Nat.noConfusion h, fun _ => hNextW, hNextE, Nat.le_refl 2⟩
  | ⟨0, _, 1⟩, hs =>
    absurd (hs.2.1 (Nat.le_refl 1)) (Nat.not_succ_le_zero 0)
  | ⟨1, _, 1⟩, hs =>
    ⟨fun _ => Nat.le_refl 2,
     fun h1 => absurd h1 (Nat.not_succ_le_zero 0),
     hs.2.2.1,
     Nat.zero_le 2⟩
  | ⟨2, _, 1⟩, hs =>
    ⟨fun _ => Nat.le_succ 2,
     fun h1 => absurd h1 (Nat.not_succ_le_zero 0),
     hs.2.2.1,
     Nat.zero_le 2⟩
  | ⟨k + 3, e, 1⟩, hs =>
    ⟨fun _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)),
     fun h1 => absurd h1 (Nat.not_succ_le_zero 0),
     Nat.le_trans hs.2.2.1 (Nat.le_add_right e 1),
     Nat.zero_le 2⟩
  | ⟨0, _, 2⟩, hs =>
    absurd (hs.2.1 (Nat.le_succ 1)) (Nat.not_succ_le_zero 0)
  | ⟨1, _, 2⟩, hs =>
    ⟨fun h0 => Nat.noConfusion h0,
     fun _ => Nat.le_succ 1,
     hs.2.2.1,
     Nat.le_succ 1⟩
  | ⟨2, _, 2⟩, hs =>
    ⟨fun h0 => Nat.noConfusion h0,
     fun _ => Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2),
     hs.2.2.1,
     Nat.le_succ 1⟩
  | ⟨k + 3, e, 2⟩, hs =>
    ⟨fun h0 => Nat.noConfusion h0,
     fun _ => Nat.le_trans (Nat.le_succ 1) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))),
     Nat.le_trans hs.2.2.1 (Nat.le_add_right e 1),
     Nat.le_succ 1⟩
  | ⟨_, _, n + 3⟩, hs =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hs.2.2.2)) (Nat.not_succ_le_zero n)

/-- `BudgetModel` instance for full deliberation (`ctrlCost = 3`) on `spotStep`. -/
def spotFullBudgetModel : BudgetModel SpotState SpotAct where
  reserve s := s.energy
  viable := spotViable
  floor := 1
  viable_implies_floor _ hV := hV.2
  floor_pos := Nat.le_refl 1
  step := spotStep 3
  maxGain := 3
  basalCost := 1
  ctrlCost := 3
  reserve_bound s a := by
    cases a with
    | drink =>
      change s.energy + 2 - (1 + 3) ≤ s.energy + 3 - (1 + 3)
      exact Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.le_succ 2) s.energy) 4
    | eat =>
      exact Nat.le_refl _

/-- **Metabolic Sweet Spot (`compressed_proto_valence_metabolic_sweet_spot`):**
On the exact same `spotStep` physics from `spotInit = ⟨2, 4, 1⟩`:
1. Myopic reflex (`reflexRouter`, `c = 0`) leaves `spotViable` in 2 steps at the delayed cliff;
2. Full deliberation (`c = 3`) starves its own energy reserve within `≤ 5` steps for EVERY
   policy `ctrl : SpotState → SpotAct`;
3. Compressed multi-channel proto-valence router (`pvRouter`, `c = 1`) admits a
   `Becoming.Viability.Certificate` (`spotCert`) and stays in `Becoming.Viability.Kernel` forever. -/
theorem compressed_proto_valence_metabolic_sweet_spot :
    ¬ Becoming.Viability.Kernel (spotControlledProcess reflexRouter 0) spotViable spotInit ∧
    (∀ ctrl : SpotState → SpotAct,
      ¬ Becoming.Viability.Kernel (spotControlledProcess ctrl 3) spotViable spotInit) ∧
    Becoming.Viability.Certificate (spotControlledProcess pvRouter 1) spotViable spotCert ∧
    Becoming.Viability.Kernel (spotControlledProcess pvRouter 1) spotViable spotInit := by
  have hReflexDies :
      ¬ Becoming.Viability.Kernel (spotControlledProcess reflexRouter 0) spotViable spotInit := by
    intro hK
    have hStep1 : (spotControlledProcess reflexRouter 0).step spotInit () ⟨1, 6, 0⟩ := rfl
    have hStep2 : (spotControlledProcess reflexRouter 0).step ⟨1, 6, 0⟩ () ⟨0, 7, 2⟩ := rfl
    have hReachDead :
        Becoming.Reach (spotControlledProcess reflexRouter 0) spotInit ⟨0, 7, 2⟩ :=
      ⟨[(), ()], .cons hStep1 (.cons hStep2 (.nil _))⟩
    exact Nat.not_succ_le_zero 0 (hK ⟨0, 7, 2⟩ hReachDead).1
  have hFullStarves : ∀ ctrl : SpotState → SpotAct,
      ¬ Becoming.Viability.Kernel (spotControlledProcess ctrl 3) spotViable spotInit := by
    intro ctrl hK
    let r : Becoming.Run (budgetProcess spotFullBudgetModel) :=
      { state := fun k =>
          Becoming.Viability.iterMap (fun s => spotStep 3 s (ctrl s)) k spotInit
        act := fun k =>
          ctrl (Becoming.Viability.iterMap (fun s => spotStep 3 s (ctrl s)) k spotInit)
        step := fun k =>
          Becoming.Viability.iterMap_succ_apply (fun s => spotStep 3 s (ctrl s)) k spotInit }
    match (full_deliberation_starves_own_reserve spotFullBudgetModel (Nat.le_refl 4)).1 r with
    | ⟨k, _, hDead⟩ =>
      exact hDead (hK (r.state k) (Becoming.Viability.reach_detProcess_iterMap _ k spotInit))
  have hCert : Becoming.Viability.Certificate
      (spotControlledProcess pvRouter 1) spotViable spotCert :=
    { within := fun ⟨w, e, h⟩ hs =>
        ⟨match h, hs with
         | 0, hs => Nat.le_trans (Nat.le_succ 1) (hs.1 rfl)
         | _ + 1, hs => hs.2.1 (Nat.succ_le_succ (Nat.zero_le _)),
         hs.2.2.1⟩
      closed := fun s _ t hStep hs => by
        have hEq : t = spotStep 1 s (pvRouter s) := hStep
        exact hEq ▸ pvRouter_preserves_spotCert s hs }
  have hInitCert : spotCert spotInit :=
    ⟨fun h => Nat.noConfusion h,
     fun _ => Nat.le_succ 1,
     Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)),
     Nat.le_succ 1⟩
  have hPvKernel :
      Becoming.Viability.Kernel (spotControlledProcess pvRouter 1) spotViable spotInit :=
    hCert.kernel hInitCert
  exact ⟨hReflexDies, hFullStarves, hCert, hPvKernel⟩

end ProtoValenceGenesis.MultiChannelAndBudget
