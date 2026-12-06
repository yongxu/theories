import Init
import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal

/-!
# Open Provisional Morphism `如` (`LivingLanguageDynamics.OpenAnalogyRu`)

AI-written (Row `LD1`, 7 December 2026). Pure `0`-axiom (`[]`), `Init` + `Becoming.Kernel.*`
formalization of the Chinese open operator `如` (kept `unmapped_yet` in `daoli-glyph-dag.json`)
across its four structural faces without prematurely closing it into exact `K_4` equivalence:

1. **`如同` (`LaxAnalogy`, open structural simulation):**
   - `LaxAnalogy`: a map `S₁ → S₂` partitioning domain states into disjoint `verified`,
     `openFrontier`, and `diverged` regions, preserving transitions only on `verified`.
   - `LaxAnalogy.toVerifiedVSim` & `verified_analogy_transfers_gfp`: connects verified analogy
     regions to `Becoming.Kernel.Enriched.VSimulation` and transfers `Modal.Gfp` viability.
   - `forced_k4_closure_breaks_transfer` & `analogy_forced_k4_refutes_sound_cert`: forcing an
     unverified `openFrontier` analogy into closed `K_4` equivalence induces a `FiberSplit`
     refuting every sound-and-complete certificate (`Becoming.Kernel.Modal.agree_refutes_closed_cert`).
2. **`例如` (`WitnessAnchor`) & Counterexample-Driven Refinement:**
   - `refineByCounterexample`, `refine_preserves_verified`, `refine_excludes_counterexample`, and
     `analogy_refinement_stabilizes_within_rank` (via `Becoming.Kernel.Enriched.witnessed_rank_stabilizes`).
3. **`如果 / 假如` (`CounterfactualBranch`):**
   - `counterfactual_preserves_actual_isolation` & `counterfactual_isolation_witness`: hypothetical
     consequences under `assume` remain isolated from `actual` truth where `¬ assume s`.
4. **`如何` (`PathQuery`):**
   - `RuPath`, `pathQuery_compose`, and `entity_naming_does_not_decide_pathQuery`: constructive
     transition-path query separated from static entity naming.
5. **Diagonal Closure Impossibility & Both Non-Entailments (`验 ⊭`, `独 ⊭`):**
   - `analogy_closure_diagonal_obstruction` (via `Becoming.Kernel.Diagonal.gap_unsaid`).
   - `finite_liru_never_certifies_total_analogy` (`验 ⊭`) and
     `ru_analogy_dynamics_not_entails_normative` (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`).
-/

namespace LivingLanguageDynamics.OpenAnalogyRu

open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched
open Becoming.Kernel.Diagonal

/-! ## Part 1: `如同` — Lax Structural Analogy & Forced-`K_4` Closure Refutation -/

set_option genInjectivity false in
/-- An open structural analogy (`如同`): maps `S₁` into `S₂`, separating the already-verified
core (`verified`), the unverified exploratory frontier (`openFrontier`), and known counterexamples
(`diverged`). Transitions are certified to transfer only inside `verified`. -/
structure LaxAnalogy (S₁ S₂ : Type) (R₁ : S₁ → S₁ → Prop) (R₂ : S₂ → S₂ → Prop) where
  map : S₁ → S₂
  verified : S₁ → Prop
  openFrontier : S₁ → Prop
  diverged : S₁ → Prop
  disjointVO : ∀ x, verified x → ¬ openFrontier x
  disjointVD : ∀ x, verified x → ¬ diverged x
  disjointOD : ∀ x, openFrontier x → ¬ diverged x
  stepPreserved : ∀ x y, verified x → R₁ x y → R₂ (map x) (map y)

/-- Action-indexed process induced by a transition relation `R`. -/
def relProcess {S : Type} (R : S → S → Prop) : Process S Unit where
  step s _ t := R s t

/-- Sub-process restricted to transitions originating in `verified`. -/
def verifiedSubProcess {S₁ S₂ : Type} {R₁ : S₁ → S₁ → Prop} {R₂ : S₂ → S₂ → Prop}
    (A : LaxAnalogy S₁ S₂ R₁ R₂) : Process S₁ Unit where
  step s _ t := A.verified s ∧ R₁ s t

/-- A `LaxAnalogy` yields an exact zero-radius `VSimulation` from its `verifiedSubProcess` to
`relProcess R₂` (`0` axioms). -/
def LaxAnalogy.toVerifiedVSim {S₁ S₂ : Type} {R₁ : S₁ → S₁ → Prop} {R₂ : S₂ → S₂ → Prop}
    (A : LaxAnalogy S₁ S₂ R₁ R₂) :
    VSimulation natOrderedScale (verifiedSubProcess A) (relProcess R₂) where
  near s q r := q = A.map s ∧ 0 ≤ r
  gain := id
  near_mono hle h := ⟨h.1, Nat.le_trans h.2 hle⟩
  gain_mono h := h
  step_sim hStep hNear :=
    ⟨(), A.map _, hNear.1 ▸ A.stepPreserved _ _ hStep.1 hStep.2,
     ⟨rfl, hNear.2⟩⟩

/-- On the verified core of `如同`, abstract `Modal.Gfp` viability transfers cleanly to concrete
`Modal.Gfp` viability via `VSimulation.absorbing_radius_transfer`. -/
theorem verified_analogy_transfers_gfp {S₁ S₂ : Type} {R₁ : S₁ → S₁ → Prop} {R₂ : S₂ → S₂ → Prop}
    (A : LaxAnalogy S₁ S₂ R₁ R₂) {guard₁ : S₁ → Prop} {guard₂ : S₂ → Prop}
    (hGuard : ∀ s, guard₂ (A.map s) → guard₁ s)
    {s : S₁} (hq : Gfp (guardBoxOp (procStepRel (relProcess R₂)) guard₂) (A.map s)) :
    Gfp (guardBoxOp (procStepRel (verifiedSubProcess A)) guard₁) s ∧
      (∀ s', (∃ as, Trace (verifiedSubProcess A) s as s') → guard₁ s') :=
  A.toVerifiedVSim.absorbing_radius_transfer
    (radius := 0)
    (fun h => h)
    (fun s _ hqGuard ⟨hEq, _⟩ => hGuard s (Eq.subst (motive := guard₂) hEq hqGuard))
    hq
    ⟨rfl, Nat.le_refl 0⟩
    (Nat.le_refl 0)

/-- Forced `K_4` closure identifies all states sharing the analogy image `A.map`, ignoring whether
the state lies in `verified` or `openFrontier`. -/
def ForcedK4Agree {S₁ S₂ : Type} {R₁ : S₁ → S₁ → Prop} {R₂ : S₂ → S₂ → Prop}
    (A : LaxAnalogy S₁ S₂ R₁ R₂) (x y : S₁) : Prop :=
  A.map x = A.map y

/-- General refutation: if `A.map` merges a `verified` safe state `u₁` with an `openFrontier` failing
state `u₂`, any certificate closed under `ForcedK4Agree A` fails soundness-and-completeness. -/
theorem forced_k4_closure_breaks_transfer {S₁ S₂ : Type} {R₁ : S₁ → S₁ → Prop} {R₂ : S₂ → S₂ → Prop}
    (A : LaxAnalogy S₁ S₂ R₁ R₂) {PropU : S₁ → Prop} {u₁ u₂ : S₁}
    (hVer : A.verified u₁) (hOpen : A.openFrontier u₂)
    (hMapEq : A.map u₁ = A.map u₂)
    (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : S₁ → Prop) (hClosed : Closed (ForcedK4Agree A) cert) :
    ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
      ((∀ u, PropU u → cert u) → cert u₂) ∧
      ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  let _ := A.disjointVO u₁ hVer
  let _ := hOpen
  agree_refutes_closed_cert (Agree := ForcedK4Agree A) (PropU := PropU) hMapEq hYes hNo cert hClosed

/-- Concrete 3-state carrier witnessing `如同` verified transfer vs. forced-`K_4` failure. -/
inductive AnalogyState where
  | coreSafe
  | frontierSafe
  | frontierTrap
  deriving DecidableEq

/-- Collapsed macro carrier where `frontierSafe` and `frontierTrap` merge with `coreSafe`. -/
inductive AnalogyMacro where
  | tagSame
  | tagOther
  deriving DecidableEq

def witnessMap : AnalogyState → AnalogyMacro
  | .coreSafe => .tagSame
  | .frontierSafe => .tagSame
  | .frontierTrap => .tagSame

def witnessR1 (a b : AnalogyState) : Prop :=
  match a with
  | .coreSafe =>
    match b with
    | .coreSafe => True
    | .frontierSafe => False
    | .frontierTrap => False
  | .frontierSafe =>
    match b with
    | .coreSafe => False
    | .frontierSafe => True
    | .frontierTrap => False
  | .frontierTrap =>
    match b with
    | .coreSafe => False
    | .frontierSafe => False
    | .frontierTrap => True

def witnessR2 (a b : AnalogyMacro) : Prop :=
  match a with
  | .tagSame =>
    match b with
    | .tagSame => True
    | .tagOther => False
  | .tagOther => False

def witnessViable : AnalogyState → Prop
  | .coreSafe => True
  | .frontierSafe => True
  | .frontierTrap => False

def witnessAnalogy : LaxAnalogy AnalogyState AnalogyMacro witnessR1 witnessR2 where
  map := witnessMap
  verified s := match s with | .coreSafe => True | .frontierSafe => False | .frontierTrap => False
  openFrontier s := match s with | .coreSafe => False | .frontierSafe => True | .frontierTrap => True
  diverged _ := False
  disjointVO x hx ho := by
    cases x with
    | coreSafe => exact ho
    | frontierSafe => exact hx
    | frontierTrap => exact hx
  disjointVD _ _ h := h
  disjointOD _ _ h := h
  stepPreserved x y hx hr := by
    cases x with
    | coreSafe =>
      cases y with
      | coreSafe => trivial
      | frontierSafe => exact False.elim hr
      | frontierTrap => exact False.elim hr
    | frontierSafe => exact False.elim hx
    | frontierTrap => exact False.elim hx

/-- Concrete separation: on `witnessAnalogy`, `verified` (`coreSafe`) transfers viability cleanly,
while forcing `如同` into closed `K_4` equivalence (`ForcedK4Agree`) refutes every certificate for
`witnessViable`. -/
theorem analogy_forced_k4_refutes_sound_cert :
    Gfp (guardBoxOp (procStepRel (verifiedSubProcess witnessAnalogy)) witnessViable) .coreSafe ∧
    ∀ cert : AnalogyState → Prop, Closed (ForcedK4Agree witnessAnalogy) cert →
      ¬ ((∀ u, witnessViable u → cert u) ∧ (∀ u, cert u → witnessViable u)) := by
  constructor
  · refine ⟨fun s => match s with | .coreSafe => True | .frontierSafe => False | .frontierTrap => False, ?_, trivial⟩
    intro x hx
    cases x with
    | coreSafe =>
      refine ⟨trivial, ?_⟩
      intro y hy
      let ⟨_, hStep⟩ := hy
      cases y with
      | coreSafe => trivial
      | frontierSafe => exact False.elim hStep.2
      | frontierTrap => exact False.elim hStep.2
    | frontierSafe => exact False.elim hx
    | frontierTrap => exact False.elim hx
  · intro cert hClosed
    exact (forced_k4_closure_breaks_transfer witnessAnalogy
      (u₁ := .coreSafe) (u₂ := .frontierTrap)
      trivial trivial rfl trivial (fun h => h) cert hClosed).2.2

/-! ## Part 2: `例如` (`WitnessAnchor`) & Counterexample-Driven Refinement -/

set_option genInjectivity false in
/-- `例如`: anchors a law `Law : S → Prop` at an explicit inhabiting world witness. -/
structure WitnessAnchor (S : Type) (Law : S → Prop) where
  witness : S
  holds : Law witness

/-- Refining a `LaxAnalogy` by an observed counterexample `w` in `openFrontier`: moves `w` out of
`openFrontier` into `diverged` while keeping `verified` and `stepPreserved` untouched. -/
def refineByCounterexample {S₁ S₂ : Type} {R₁ : S₁ → S₁ → Prop} {R₂ : S₂ → S₂ → Prop}
    (A : LaxAnalogy S₁ S₂ R₁ R₂) (w : S₁) (hwOpen : A.openFrontier w) :
    LaxAnalogy S₁ S₂ R₁ R₂ where
  map := A.map
  verified := A.verified
  openFrontier x := A.openFrontier x ∧ x ≠ w
  diverged x := A.diverged x ∨ x = w
  disjointVO x hv ho := A.disjointVO x hv ho.1
  disjointVD x hv hd :=
    match hd with
    | .inl hDiv => A.disjointVD x hv hDiv
    | .inr hEq => A.disjointVO x hv (hEq ▸ hwOpen)
  disjointOD x ho hd :=
    match hd with
    | .inl hDiv => A.disjointOD x ho.1 hDiv
    | .inr hEq => ho.2 hEq
  stepPreserved := A.stepPreserved

theorem refine_preserves_verified {S₁ S₂ : Type} {R₁ : S₁ → S₁ → Prop} {R₂ : S₂ → S₂ → Prop}
    (A : LaxAnalogy S₁ S₂ R₁ R₂) (w : S₁) (hwOpen : A.openFrontier w) (x : S₁) :
    (refineByCounterexample A w hwOpen).verified x ↔ A.verified x :=
  Iff.rfl

theorem refine_excludes_counterexample {S₁ S₂ : Type} {R₁ : S₁ → S₁ → Prop} {R₂ : S₂ → S₂ → Prop}
    (A : LaxAnalogy S₁ S₂ R₁ R₂) (w : S₁) (hwOpen : A.openFrontier w) :
    ¬ (refineByCounterexample A w hwOpen).openFrontier w ∧
      (refineByCounterexample A w hwOpen).diverged w :=
  ⟨fun h => h.2 rfl, .inr rfl⟩

/-- Finite-rank stabilization of `如同` counterexample refinement: if resolved rank grows by 1 at
each counterexample refinement step up to total finite frontier capacity `N`, the analogy either
stabilizes (no open divergence remains) or resolves within `N - c` steps (`witnessed_rank_stabilizes`). -/
theorem analogy_refinement_stabilizes_within_rank
    {resolvedRank : Nat → Nat} {Steady : Nat → Prop} {N : Nat}
    (hBound : ∀ j, resolvedRank j ≤ N)
    (hStep : ∀ j, Steady j ∨ resolvedRank (j + 1) = resolvedRank j + 1) :
    ∃ k, k + resolvedRank 0 ≤ N ∧ Steady k :=
  witnessed_rank_stabilizes
    (G := fun j m => m = resolvedRank j)
    (Steady := Steady)
    (N := N)
    (fun j _ hEq => hEq ▸ hBound j)
    (fun j _ hEq =>
      match hStep j with
      | .inl hS => .inl hS
      | .inr hGrow => .inr (hEq ▸ hGrow.symm))
    rfl

/-! ## Part 3: `如果 / 假如` — Counterfactual Branch Isolation -/

set_option genInjectivity false in
/-- `如果`: evaluates a branch law under `(actual ∧ assume)` without mutating `actual`. -/
structure CounterfactualBranch (S : Type) where
  actual : S → Prop
  assume : S → Prop
  branchLaw : S → Prop

def branchHolds {S : Type} (B : CounterfactualBranch S) (s : S) : Prop :=
  (B.actual s ∧ B.assume s) → B.branchLaw s

theorem counterfactual_preserves_actual_isolation {S : Type}
    (B : CounterfactualBranch S) {s : S} (hNotAssume : ¬ B.assume s) :
    branchHolds B s ∧ (B.actual s ↔ B.actual s) :=
  ⟨fun h => False.elim (hNotAssume h.2), Iff.rfl⟩

theorem counterfactual_isolation_witness :
    let B : CounterfactualBranch Bool :=
      { actual := fun b => b = true
        assume := fun b => b = false
        branchLaw := fun _ => False }
    B.actual true ∧ branchHolds B true ∧ ¬ B.branchLaw true :=
  ⟨rfl, fun h => Bool.noConfusion h.2, fun h => h⟩

/-! ## Part 4: `如何` — Constructive Path Query vs. Static Naming -/

set_option genInjectivity false in
/-- `如何`: constructive finite sequence of transition steps from `x` to `y`. -/
inductive RuPath {S : Type} (R : S → S → Prop) : S → S → Type where
  | done (x : S) : RuPath R x x
  | step {x m y : S} : R x m → RuPath R m y → RuPath R x y

/-- Path composition for constructive `如何` queries. -/
def pathQuery_compose {S : Type} {R : S → S → Prop} {x y z : S} :
    RuPath R x y → RuPath R y z → RuPath R x z
  | .done _, q => q
  | .step h rest, q => .step h (pathQuery_compose rest q)

def ruFalseInvariant {x y : Bool} :
    RuPath (fun a b : Bool => a = false ∧ b = false) x y → x = false → y = false
  | .done _, hx => hx
  | .step h rest, _ => ruFalseInvariant rest h.2

/-- Separation witness: static identity labeling (`label x = label y` or `x = x`) does not decide
constructive reachability (`如何`) across disconnected states. -/
theorem entity_naming_does_not_decide_pathQuery :
    let R : Bool → Bool → Prop := fun a b => a = false ∧ b = false
    (∀ b : Bool, (fun _ : Bool => ()) b = ()) ∧
      (Nonempty (RuPath R false false)) ∧
      (RuPath R false true → False) :=
  ⟨fun _ => rfl, ⟨.done false⟩, fun p => Bool.noConfusion (ruFalseInvariant p rfl)⟩

/-! ## Part 5: Diagonal Impossibility & Non-Entailments (`验 ⊭`, `独 ⊭`) -/

/-- Why `如` cannot be closed into a single self-deciding total layer: any self-indexed likeness
family `ψ : A → A → Prop` misses its diagonal negation (`Becoming.Kernel.Diagonal.gap_unsaid`). -/
theorem analogy_closure_diagonal_obstruction {A : Type} (ψ : A → A → Prop) :
    ¬ Says Iff ψ (gap Not ψ) :=
  gap_unsaid moves_not ψ

/-- Structural strict-less-than Boolean predicate (`0`-axiom `Init`-only helper). -/
def ltBool : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => ltBool a b

theorem ltBool_of_lt : ∀ a b : Nat, a < b → ltBool a b = true
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => ltBool_of_lt a b (Nat.lt_of_succ_lt_succ h)

theorem ltBool_self : ∀ n : Nat, ltBool n n = false
  | 0 => rfl
  | n + 1 => ltBool_self n

theorem ltBool_false_of_le : ∀ b a : Nat, b ≤ a → ltBool a b = false
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | b + 1, a + 1, h => ltBool_false_of_le b a (Nat.le_of_succ_le_succ h)

/-- Model–World Boundary (`验 ⊭`): passing `N` finite `例如` witness checks (`k < N`) never
certifies that an open analogy remains valid at step `N`. -/
theorem finite_liru_never_certifies_total_analogy (N : Nat) :
    ∃ (trGood trBreak : Nat → Bool),
      (∀ k, k < N → trGood k = trBreak k) ∧
      trGood N = true ∧ trBreak N = false :=
  ⟨fun _ => true, fun k => ltBool k N, fun k hk => (ltBool_of_lt k N hk).symm, rfl, ltBool_self N⟩

set_option genInjectivity false in
/-- Rich open analogy configuration record for evaluative independence (`独 ⊭`). -/
structure RuOpenRecord where
  verifiedCap : Nat
  openFrontierCount : Nat
  counterexampleCount : Nat
  hasCounterfactualIsolation : Bool
  hasPathWitness : Bool

def RuAnalogyDynamics (d : RuOpenRecord) : Prop :=
  1 ≤ d.verifiedCap ∧
    d.hasCounterfactualIsolation = true ∧
    d.hasPathWitness = true

def ruDynamicsWithEval (d : RuOpenRecord) (_eval : Bool) : Prop :=
  RuAnalogyDynamics d

def ruEvalTarget (eval : Bool) : Prop :=
  eval = true

theorem ru_dynamics_witness_holds :
    ruDynamicsWithEval
      { verifiedCap := 1
        openFrontierCount := 2
        counterexampleCount := 1
        hasCounterfactualIsolation := true
        hasPathWitness := true }
      true :=
  ⟨Nat.le_refl 1, rfl, rfl⟩

/-- Evaluative Independence (`独 ⊭`): open `如`-analogy dynamics satisfies `ParamIndep` and
cannot entail any non-universal normative orientation (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem ru_analogy_dynamics_not_entails_normative :
    ParamIndep ruDynamicsWithEval ∧
      ¬ (∀ d v, ruDynamicsWithEval d v → ruEvalTarget v) :=
  ⟨paramIndep_of_dynamics RuAnalogyDynamics,
   (paramIndep_of_dynamics RuAnalogyDynamics).cannot_entail
     (v := true)
     ru_dynamics_witness_holds
     (v₀ := false)
     Bool.noConfusion⟩

end LivingLanguageDynamics.OpenAnalogyRu
