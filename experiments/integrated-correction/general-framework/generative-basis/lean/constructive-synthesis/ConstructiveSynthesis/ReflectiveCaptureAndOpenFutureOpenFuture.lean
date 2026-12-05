import ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureTheory

/-!
# AG EF Open-Future Reachability & Firewall 2 (`ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureOpenFuture`)

Split Section 4 (`OpenFuturePreservation` + Grammar/Branching bridges) of
`ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`.
-/

namespace ConstructiveSynthesis.ReflectiveCapture

open Becoming Generative

universe u v w z

/-! ## Section 4: `AG EF` Open-Future Reachability Preservation & Firewall 2 (`not_entails`) -/

section OpenFuturePreservation

/-- **`AG EF` Open-Future Reachability:** along every state `t` reachable from `s`, every target
predicate `g` in `targets` remains reachable (`∃ u, Reach P t u ∧ g u`). -/
def OpenFuture {S : Type u} {A : Type v} (P : Process S A)
    (targets : (S → Prop) → Prop) (s : S) : Prop :=
  ∀ t, Reach P s t → ∀ g, targets g → ∃ u, Reach P t u ∧ g u

/-- `OpenFuture` is an invariant of `P`: no admissible step from an open-future state can close
any target in `targets`. -/
theorem openFuture_invariant {S : Type u} {A : Type v} (P : Process S A)
    (targets : (S → Prop) → Prop) :
    Invariant P (OpenFuture P targets) :=
  fun _ _ _ hstep hOpen t hreach g hg =>
    hOpen t ((Reach.of_step hstep).trans hreach) g hg

/-- Monotonicity of `OpenFuture` in the target family (narrower target set is easier to keep open). -/
theorem openFuture_mono_targets {S : Type u} {A : Type v} {P : Process S A}
    {targets targets' : (S → Prop) → Prop}
    (hSub : ∀ g, targets' g → targets g) {s : S}
    (hOpen : OpenFuture P targets s) :
    OpenFuture P targets' s :=
  fun t hreach g hg => hOpen t hreach g (hSub g hg)

/-- Exact CTL one-step unfolding of `AG EF`: `OpenFuture P targets s` holds iff every target is
reachable from `s` and every immediate successor satisfies `OpenFuture P targets`. -/
theorem openFuture_step_iff {S : Type u} {A : Type v} {P : Process S A}
    {targets : (S → Prop) → Prop} {s : S} :
    OpenFuture P targets s ↔
      (∀ g, targets g → ∃ u, Reach P s u ∧ g u) ∧
        ∀ a s', P.step s a s' → OpenFuture P targets s' := by
  constructor
  · intro hOpen
    exact ⟨fun g hg => hOpen s (Reach.refl P s) g hg,
      fun a s' hstep => openFuture_invariant P targets s a s' hstep hOpen⟩
  · intro ⟨hNow, hNext⟩ t hreach g hg
    cases hreach with
    | intro as tr =>
      cases tr with
      | nil _ => exact hNow g hg
      | cons hstep rest => exact hNext _ _ hstep t ⟨_, rest⟩ g hg

/-- **Exact structural identity between `OpenFuture` and `Viability.Kernel`:**
`OpenFuture P targets s` is definitionally identical (`Iff.rfl`) to `Viability.Kernel P`
applied to the non-local reachability guard `fun t => ∀ g, targets g → ∃ u, Reach P t u ∧ g u`.
Hence `OpenFuture` is NOT universally stronger than arbitrary safety guards; rather, it is the
invariance kernel of the reachability-preservation guard and strictly strengthens *local/static*
safety guards that permit irreversible trap branches inside the safe region. -/
theorem openFuture_iff_kernel_reachAll {S : Type u} {A : Type v} (P : Process S A)
    (targets : (S → Prop) → Prop) (s : S) :
    OpenFuture P targets s ↔
      Viability.Kernel P (fun t => ∀ g, targets g → ∃ u, Reach P t u ∧ g u) s :=
  Iff.rfl

/-! ### Exact relationship with local/static safety (`Viability.Kernel`) -/

/-- Four-state branch arena: `hub` branches irreversibly into `leftTrap` or `rightGoal`, all
three strictly inside the safe guard `≠ collapsed`. -/
inductive SafeBranchState where
  | hub : SafeBranchState
  | leftTrap : SafeBranchState
  | rightGoal : SafeBranchState
  | collapsed : SafeBranchState

def safeGuard (s : SafeBranchState) : Prop :=
  s ≠ .collapsed

def irreversibleBranchStep (s : SafeBranchState) (_ : Unit) (t : SafeBranchState) : Prop :=
  match s with
  | .hub =>
    match t with
    | .leftTrap => True
    | .rightGoal => True
    | .hub => False
    | .collapsed => False
  | .leftTrap =>
    match t with
    | .leftTrap => True
    | .hub => False
    | .rightGoal => False
    | .collapsed => False
  | .rightGoal =>
    match t with
    | .rightGoal => True
    | .hub => False
    | .leftTrap => False
    | .collapsed => False
  | .collapsed => False

def irreversibleBranchProcess : Process SafeBranchState Unit :=
  ⟨irreversibleBranchStep⟩

def branchTargets (g : SafeBranchState → Prop) : Prop :=
  g = (fun s => s = .leftTrap) ∨ g = (fun s => s = .rightGoal)

theorem irreversibleBranch_guard_inv : Invariant irreversibleBranchProcess safeGuard := by
  intro s a t hstep hs
  cases s <;> cases a <;> cases t <;> first | exact (fun h => SafeBranchState.noConfusion h) | exact False.elim hstep

theorem leftTrap_absorbing :
    Invariant irreversibleBranchProcess (fun s => s = .leftTrap) := by
  intro s a t hstep hs
  subst hs
  cases a
  cases t with
  | leftTrap => rfl
  | hub => exact False.elim hstep
  | rightGoal => exact False.elim hstep
  | collapsed => exact False.elim hstep

/-- **`OpenFuture` strictly strengthens local/static safety guards that admit an irreversible
safe trap branch:** from `.hub`, the static guard `safeGuard` holds eternally (`Viability.Kernel`,
and `safeGuard` is non-trivial since `.collapsed` fails it) AND every target in `branchTargets` is
initially reachable; yet `¬ OpenFuture` because stepping to `.leftTrap` stays inside `safeGuard`
while permanently closing `.rightGoal`. (See `openFuture_iff_kernel_reachAll` for the exact
identity with `Kernel` of the reachability guard, and `openFuture_not_stronger_than_arbitrary_safety`
for the converse direction against an unrelated static guard.) -/
theorem openFuture_strictly_stronger_than_safety :
    (¬ safeGuard .collapsed) ∧
      Viability.Kernel irreversibleBranchProcess safeGuard .hub ∧
      (∀ g, branchTargets g → ∃ u, Reach irreversibleBranchProcess .hub u ∧ g u) ∧
      ¬ OpenFuture irreversibleBranchProcess branchTargets .hub := by
  have hKernel : Viability.Kernel irreversibleBranchProcess safeGuard .hub :=
    fun t hreach => irreversibleBranch_guard_inv.reach hreach (fun h => SafeBranchState.noConfusion h)
  have hInitReach : ∀ g, branchTargets g → ∃ u, Reach irreversibleBranchProcess .hub u ∧ g u := by
    intro g hg
    cases hg with
    | inl hL =>
      subst hL
      exact ⟨.leftTrap, Reach.of_step (a := ()) trivial, rfl⟩
    | inr hR =>
      subst hR
      exact ⟨.rightGoal, Reach.of_step (a := ()) trivial, rfl⟩
  have hNotOpen : ¬ OpenFuture irreversibleBranchProcess branchTargets .hub := by
    intro hOpen
    obtain ⟨u, hreach, hu⟩ := hOpen .leftTrap (Reach.of_step (a := ()) trivial)
      (fun s => s = .rightGoal) (Or.inr rfl)
    have hEqLeft : u = .leftTrap := leftTrap_absorbing.reach hreach rfl
    rw [hEqLeft] at hu
    exact SafeBranchState.noConfusion hu
  exact ⟨fun h => h rfl, hKernel, hInitReach, hNotOpen⟩

/-! ### Composition loss under irreversible coupling vs. revocable handoff preservation -/

/-- A single open two-mode process on `Bool` where both modes can freely switch and self-loop. -/
def openBoolProcess : Process Bool Unit :=
  ⟨fun _ _ _ => True⟩

def boolTargets (g : Bool → Prop) : Prop :=
  g = (fun b => b = false) ∨ g = (fun b => b = true)

theorem openBoolProcess_openFuture (b : Bool) :
    OpenFuture openBoolProcess boolTargets b := by
  intro t _ g hg
  cases hg with
  | inl hF =>
    subst hF
    exact ⟨false, Reach.of_step (a := ()) trivial, rfl⟩
  | inr hT =>
    subst hT
    exact ⟨true, Reach.of_step (a := ()) trivial, rfl⟩

/-- **Converse separation against arbitrary static safety guards:** `OpenFuture` does NOT imply
arbitrary static safety guards — `openBoolProcess` satisfies `OpenFuture` from `false` yet
violates the static guard `fun b => b = false` in one step. -/
theorem openFuture_not_stronger_than_arbitrary_safety :
    OpenFuture openBoolProcess boolTargets false ∧
      ¬ Viability.Kernel openBoolProcess (fun b => b = false) false :=
  ⟨openBoolProcess_openFuture false,
    fun hK => Bool.noConfusion (hK true (Reach.of_step (a := ()) trivial))⟩

/-- Irreversible synchronous coupling of two `openBoolProcess` components: once both components
simultaneously enter `true` (`(true, true)`), they lock irreversibly into `(true, true)`. -/
def irrevCoupledStep (s : Bool × Bool) (_ : Unit) (t : Bool × Bool) : Prop :=
  match s.1, s.2 with
  | true, true =>
    match t.1, t.2 with
    | true, true => True
    | true, false => False
    | false, true => False
    | false, false => False
  | true, false => True
  | false, true => True
  | false, false => True

def irrevCoupledProcess : Process (Bool × Bool) Unit :=
  ⟨irrevCoupledStep⟩

def coupledBoolTargets (g : Bool × Bool → Prop) : Prop :=
  g = (fun p => p.1 = false) ∨ g = (fun p => p.1 = true) ∨
    g = (fun p => p.2 = false) ∨ g = (fun p => p.2 = true)

theorem irrevCoupled_lock_inv :
    Invariant irrevCoupledProcess (fun p => p = (true, true)) := by
  intro s a t hstep hs
  subst hs
  cases a
  cases t with
  | mk b1 b2 =>
    cases b1 <;> cases b2
    · exact False.elim hstep
    · exact False.elim hstep
    · exact False.elim hstep
    · rfl

/-- **`OpenFuture` is not closed under arbitrary coupled sub-processes / irreversible
synchronization restrictions:** two subsystems `P₁ = openBoolProcess` and `P₂ = openBoolProcess`
each satisfy `OpenFuture`, and every step of `irrevCoupledProcess` is a valid synchronous joint
step of `(P₁, P₂)`, yet imposing the irreversible lock-in restriction at `(true, true)` loses
`OpenFuture` because `(false, false)` reaches `(true, true)` where `p.1 = false` is permanently
unreachable. -/
theorem openFuture_lost_under_irreversible_coupling :
    OpenFuture openBoolProcess boolTargets false ∧
      OpenFuture openBoolProcess boolTargets false ∧
      (∀ s a t, irrevCoupledProcess.step s a t →
        openBoolProcess.step s.1 a t.1 ∧ openBoolProcess.step s.2 a t.2) ∧
      ¬ OpenFuture irrevCoupledProcess coupledBoolTargets (false, false) := by
  refine ⟨openBoolProcess_openFuture false, openBoolProcess_openFuture false,
    fun _ _ _ _ => ⟨trivial, trivial⟩, fun hOpen => ?_⟩
  obtain ⟨u, hreach, hu⟩ := hOpen (true, true) (Reach.of_step (a := ()) trivial)
    (fun p => p.1 = false) (Or.inl rfl)
  have hLocked : u = (true, true) := irrevCoupled_lock_inv.reach hreach rfl
  rw [hLocked] at hu
  exact Bool.noConfusion hu

/-- Lifting a target family `targets` on base space `S` along a coupled-state projection `π : C → S`. -/
def liftTargets {S : Type u} {C : Type w} (π : C → S) (targets : (S → Prop) → Prop) :
    (C → Prop) → Prop :=
  fun G => ∃ g, targets g ∧ ∀ c, G c ↔ g (π c)

/-- **Revocable Handoff Preservation Theorem:**
if base process `P` satisfies `OpenFuture P targets s₀`, and every coupled state `c` reachable
from `c₀` under coupled process `Q` admits a revocable return path to some state `c_ret` whose
projection `π c_ret` is reachable from `s₀` in `P` and from which every `P`-reachability path
lifts to `Q`, then `Q` preserves `OpenFuture` for all lifted targets! -/
theorem openFuture_preserved_under_revocable_handoff
    {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    {P : Process S A} {Q : Process C B} (π : C → S)
    {targets : (S → Prop) → Prop} {s₀ : S} {c₀ : C}
    (hOpen : OpenFuture P targets s₀)
    (hRevocable : ∀ c, Reach Q c₀ c →
      ∃ c_ret, Reach Q c c_ret ∧
        Reach P s₀ (π c_ret) ∧
        ∀ u, Reach P (π c_ret) u → ∃ c_u, Reach Q c_ret c_u ∧ π c_u = u) :
    OpenFuture Q (liftTargets π targets) c₀ := by
  intro c hReachC G ⟨g, hg, hGiff⟩
  obtain ⟨c_ret, hRet, hBaseReach, hLift⟩ := hRevocable c hReachC
  obtain ⟨u, hPathU, hgu⟩ := hOpen (π c_ret) hBaseReach g hg
  obtain ⟨c_u, hLiftU, hProjU⟩ := hLift u hPathU
  refine ⟨c_u, hRet.trans hLiftU, (hGiff c_u).mpr ?_⟩
  rw [hProjU]
  exact hgu

/-- Helper lifting a full `P`-trace to `Q` from a one-step lifting condition across differing
action types `A` and `B`. -/
theorem reach_lift_hetero {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    {P : Process S A} {Q : Process C B} (π : C → S)
    (hStepLift : ∀ c a u, P.step (π c) a u → ∃ b c', Q.step c b c' ∧ π c' = u) :
    ∀ {c : C} {u : S} {as : List A}, Trace P (π c) as u →
      ∃ c_u, Reach Q c c_u ∧ π c_u = u
  | c, _, [], .nil _ => ⟨c, Reach.refl Q c, rfl⟩
  | c, _, _ :: _, .cons hstep rest =>
    match hStepLift c _ _ hstep with
    | ⟨_, _, hqStep, hEq⟩ =>
      match reach_lift_hetero π hStepLift (hEq.symm ▸ rest) with
      | ⟨c_u, hReachRest, hProj⟩ =>
        ⟨c_u, (Reach.of_step hqStep).trans hReachRest, hProj⟩

/-- **Anchor-Revocable Step-Lifting Corollary:**
if `π c₀ = s₀`, every reachable coupled state can revoke back to `c₀`, and every single `P`-step
lifts from coupled states, then `OpenFuture` is preserved across the handoff. -/
theorem openFuture_preserved_under_step_lifting_handoff
    {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    {P : Process S A} {Q : Process C B} (π : C → S)
    {targets : (S → Prop) → Prop} {s₀ : S} {c₀ : C}
    (hProj : π c₀ = s₀)
    (hOpen : OpenFuture P targets s₀)
    (hReturnAnchor : ∀ c, Reach Q c₀ c → Reach Q c c₀)
    (hStepLift : ∀ c a u, P.step (π c) a u → ∃ b c', Q.step c b c' ∧ π c' = u) :
    OpenFuture Q (liftTargets π targets) c₀ :=
  openFuture_preserved_under_revocable_handoff π hOpen (fun c hReachC =>
    ⟨c₀, hReturnAnchor c hReachC, hProj ▸ Reach.refl P s₀,
      fun _ ⟨_, tr⟩ => reach_lift_hetero π hStepLift tr⟩)

/-- Revocable coupling witness contrasting directly with `irrevCoupledProcess`: adding a single
revocable release step `(true, true) → (false, false)` restores `OpenFuture` for lifted targets
of BOTH subsystems. -/
def revocableCoupledStep (s : Bool × Bool) (_ : Unit) (t : Bool × Bool) : Prop :=
  match s.1, s.2 with
  | true, true =>
    match t.1, t.2 with
    | false, false => True
    | true, true => True
    | true, false => False
    | false, true => False
  | true, false => True
  | false, true => True
  | false, false => True

def revocableCoupledProcess : Process (Bool × Bool) Unit :=
  ⟨revocableCoupledStep⟩

theorem revocableCoupled_return_anchor (c : Bool × Bool) :
    Reach revocableCoupledProcess c (false, false) := by
  cases c with
  | mk b1 b2 =>
    cases b1 <;> cases b2 <;> exact Reach.of_step (a := ()) trivial

theorem revocable_coupling_preserves_openFuture :
    OpenFuture revocableCoupledProcess (liftTargets Prod.fst boolTargets) (false, false) ∧
      OpenFuture revocableCoupledProcess (liftTargets Prod.snd boolTargets) (false, false) := by
  have hLeft : OpenFuture revocableCoupledProcess (liftTargets Prod.fst boolTargets) (false, false) :=
    openFuture_preserved_under_revocable_handoff Prod.fst (openBoolProcess_openFuture false)
      (fun c _ =>
        ⟨(false, false), revocableCoupled_return_anchor c, Reach.refl openBoolProcess false,
          fun u _ => ⟨(u, false), Reach.of_step (a := ()) trivial, rfl⟩⟩)
  have hRight : OpenFuture revocableCoupledProcess (liftTargets Prod.snd boolTargets) (false, false) :=
    openFuture_preserved_under_revocable_handoff Prod.snd (openBoolProcess_openFuture false)
      (fun c _ =>
        ⟨(false, false), revocableCoupled_return_anchor c, Reach.refl openBoolProcess false,
          fun u _ => ⟨(false, u), Reach.of_step (a := ()) trivial, rfl⟩⟩)
  exact ⟨hLeft, hRight⟩

/-! ### Firewall 2: Evaluative Independence & Non-Entailment of Ethical Target Choice

Note on scope: the Firewall 2 theorems below are clean parametricity consequences of
`Becoming.EvaluativeIndependence.independent_of_dynamics` (since `OpenFuture P targets s` does
not inspect any external evaluative parameter `v : V` or `sig`). They formalize the clean boundary
between dynamical reachability guarantees and external normative selection rather than claiming a
hidden dynamical obstruction. -/

/-- Bundled dynamical instance `(proc, targets, start)` for Firewall 2 parameter independence. -/
structure OpenFutureInstance (S : Type u) (A : Type v) where
  proc : Process S A
  targets : (S → Prop) → Prop
  start : S

/-- **Firewall 2A (Parameter Independence):**
holding `(P, targets, s)` fixed, `OpenFuture P targets s` is `EvaluativeIndependence.Independent`
of ANY external evaluative parameter `v : V` (ethical ranking, significance predicate, or target
protection stance), directly via `EvaluativeIndependence.independent_of_dynamics`. -/
theorem openFuture_independent_of_significance {S : Type u} {A : Type v} {V : Type w} :
    EvaluativeIndependence.Independent
      (D := OpenFutureInstance S A) (V := V)
      (fun d _ => OpenFuture d.proc d.targets d.start) :=
  EvaluativeIndependence.independent_of_dynamics
    (fun (d : OpenFutureInstance S A) => OpenFuture d.proc d.targets d.start)

/-- **Firewall 2B (Fixed-`(P, targets, s)` Target-Choice Biconditional & Refutation):**
holding `P`, `targets`, and `s` FIXED with `hOpen : OpenFuture P targets s`, `OpenFuture` entails
an evaluative commitment `Norm : V → Prop` iff `Norm` already holds universally for every `v : V`;
hence any non-universal normative choice (`∃ v₀, ¬ Norm v₀`) is NOT entailed. -/
theorem openFuture_not_entails_target_choice {S : Type u} {A : Type v} {V : Type w}
    {P : Process S A} {targets : (S → Prop) → Prop} {s : S}
    (hOpen : OpenFuture P targets s) {Norm : V → Prop} :
    ((∀ v : V, OpenFuture P targets s → Norm v) ↔ ∀ v : V, Norm v) ∧
      ∀ {v₀ : V}, ¬ Norm v₀ → ¬ (∀ v : V, OpenFuture P targets s → Norm v) := by
  let d : OpenFutureInstance S A := ⟨P, targets, s⟩
  have hInd : EvaluativeIndependence.Independent
      (D := OpenFutureInstance S A) (V := V)
      (fun inst _ => OpenFuture inst.proc inst.targets inst.start) :=
    openFuture_independent_of_significance
  refine ⟨⟨fun hEnt v => hEnt v hOpen, fun hUniv v _ => hUniv v⟩, fun {v₀} hFail hEnt => ?_⟩
  have hIff := hInd.entails_iff_universal_at_dep
    (Target := fun _ v => Norm v) (d := d) (v := v₀) hOpen
  exact hFail ((hIff.mp hEnt) v₀)

/-- **Firewall 2C (Non-Entailment of `Becoming.Unrestricted`):**
holding `(P, targets, s)` fixed with `OpenFuture P targets s`, `OpenFuture` never entails
`Becoming.Unrestricted sig` over inhabited standpoints `Pos` and formations `F`, and admits every
bounded rival significance leaving some `(p, f)` outside its region. -/
theorem openFuture_not_entails_unrestricted {S : Type u} {A : Type v} {Pos F : Type}
    {P : Process S A} {targets : (S → Prop) → Prop} {s : S}
    (hOpen : OpenFuture P targets s) (p : Pos) (f : F) :
    (¬ ∀ sig : Pos → Nat → F → Prop, OpenFuture P targets s → Unrestricted sig) ∧
      ∀ {region : Pos → F → Prop}, (∃ p' f', ¬ region p' f') →
        OpenFuture P targets s ∧ Rival (bounded region) ∧ ¬ Unrestricted (bounded region) := by
  have hNotUnr : ¬ ∀ sig : Pos → Nat → F → Prop, OpenFuture P targets s → Unrestricted sig :=
    (openFuture_not_entails_target_choice hOpen (Norm := Unrestricted (Pos := Pos) (F := F))).2
      (v₀ := fun _ _ _ => False) (fun hU => hU (p, 0, f))
  refine ⟨hNotUnr, fun {region} hOut =>
    ⟨hOpen, bounded_is_rival hOut, bounded_rival.2 hOut⟩⟩

/-- **Firewall 2D (Non-Entailment of Target-Protection Duty):**
even when `OpenFuture P targets s` holds and `targets` is nonempty, dynamics plus `targets`
never entail that an external normative stance `deserves : (S → Prop) → Prop` grants protection
priority to every `g ∈ targets`. -/
theorem openFuture_not_entails_target_protection_duty {S : Type u} {A : Type v}
    {P : Process S A} {targets : (S → Prop) → Prop} {s : S}
    (hOpen : OpenFuture P targets s) (hNonempty : ∃ g, targets g) :
    ¬ ∀ deserves : (S → Prop) → Prop,
        OpenFuture P targets s → ∀ g, targets g → deserves g :=
  match hNonempty with
  | ⟨g₀, hg₀⟩ =>
    (openFuture_not_entails_target_choice hOpen
      (Norm := fun deserves : (S → Prop) → Prop => ∀ g, targets g → deserves g)).2
      (v₀ := fun _ => False) (fun hAll => hAll g₀ hg₀)

/-! ### Relational Grammar Bridge: `Becoming.«全生成»` ↔ `OpenFuture` (`0` axioms) -/

/-- Coarse continuation `«续» R L` packaged as a single-action `Generative.Process`. -/
def coarseContinuationProcess {α : Type u} (R L : α → α → Prop) : Process α Unit :=
  ⟨fun x _ y => Becoming.«续» R L x y⟩

/-- Target predicate identifying sources of a carrying renewal edge `«传» R L E z w`. -/
def renewalSource {α : Type u} (R L E : α → α → Prop) (z : α) : Prop :=
  ∃ w, Becoming.«传» R L E z w

/-- Multi-step reachability in `coarseContinuationProcess R L` coincides constructively with
the relational grammar's coarse reach `Becoming.«所及» R L`. -/
theorem coarseContinuationProcess_reach_iff {α : Type u} (R L : α → α → Prop) (x y : α) :
    Reach (coarseContinuationProcess R L) x y ↔ Becoming.«所及» R L x y := by
  constructor
  · intro ⟨as, tr⟩
    induction tr with
    | nil s => exact .inl rfl
    | cons hStep _ ih =>
      cases ih with
      | inl hEq => exact .inr (.one (hEq ▸ hStep))
      | inr hChain => exact .inr (.more hStep hChain)
  · intro hReach
    cases hReach with
    | inl hEq => exact hEq ▸ Reach.refl (coarseContinuationProcess R L) x
    | inr hChain =>
      induction hChain with
      | one hStep => exact ⟨[()], .cons hStep (.nil _)⟩
      | more hStep _ ih =>
        match ih with
        | ⟨as, tr⟩ => exact ⟨() :: as, .cons hStep tr⟩

/-- **Relational Grammar Open-Future Equivalence (`carryingRenewal_iff_openFuture`, `0` axioms):**
Strong carrying-renewal generation (`Becoming.«全生成» R L E x`) in the foundational relational
grammar is constructively equivalent to `OpenFuture` (`AG EF`) of `coarseContinuationProcess R L`
targeting `renewalSource R L E`. Reaching a renewal source `z` from any reachable point `y`
constructively supplies the next coarse step needed for `Becoming.«不穷» R L x`. -/
theorem carryingRenewal_iff_openFuture {α : Type u} (R L E : α → α → Prop) (x : α) :
    Becoming.«全生成» R L E x ↔
      OpenFuture (coarseContinuationProcess R L) (fun g => g = renewalSource R L E) x := by
  constructor
  · intro ⟨_, hAhead⟩ t hReach g hg
    cases hg
    have hGram : Becoming.«所及» R L x t :=
      (coarseContinuationProcess_reach_iff R L x t).mp hReach
    match hAhead t hGram with
    | ⟨z, w, hTZ, hTrans⟩ =>
      exact ⟨z, (coarseContinuationProcess_reach_iff R L t z).mpr hTZ, ⟨w, hTrans⟩⟩
  · intro hOpen
    have hStepFrom : ∀ y, Becoming.«所及» R L x y →
        ∃ z w, Becoming.«所及» R L y z ∧ Becoming.«传» R L E z w := by
      intro y hXY
      have hReachXY : Reach (coarseContinuationProcess R L) x y :=
        (coarseContinuationProcess_reach_iff R L x y).mpr hXY
      match hOpen y hReachXY (renewalSource R L E) rfl with
      | ⟨z, hReachYZ, ⟨w, hTrans⟩⟩ =>
        exact ⟨z, w, (coarseContinuationProcess_reach_iff R L y z).mp hReachYZ, hTrans⟩
    refine ⟨?_, hStepFrom⟩
    intro y hXY
    match hStepFrom y hXY with
    | ⟨z, w, hYZ, hTrans⟩ =>
      cases hYZ with
      | inl hEq => exact ⟨w, hEq ▸ hTrans.1⟩
      | inr hChain => exact Becoming.«及之首步» hChain

/-! ### Branching Junctures Bridge: `Becoming.Branching.Keeps` ↔ Singleton `OpenFuture` (`0` axioms) -/

/-- **Singleton Return Equivalence (`keeps_iff_openFuture_singleton`, `0` axioms):**
A process `P` keeps configuration `s` (`Becoming.Branching.Keeps P s`) constructively if and only
if `OpenFuture P (fun g => g = (fun u => u = s)) s` holds. -/
theorem keeps_iff_openFuture_singleton {S : Type u} {A : Type v}
    (P : Process S A) (s : S) :
    Becoming.Branching.Keeps P s ↔
      OpenFuture P (fun g => g = (fun u => u = s)) s := by
  constructor
  · intro hKeeps t hReach g hg
    cases hg
    exact ⟨s, hKeeps t hReach, rfl⟩
  · intro hOpen y hReach
    match hOpen y hReach (fun u => u = s) rfl with
    | ⟨u, hYU, hu⟩ => exact hu ▸ hYU

/-- The keeping sub-process `Becoming.Branching.keeping P s` constructively maintains singleton
`OpenFuture` for `s`. -/
theorem keeping_openFuture {S : Type u} {A : Type v} (P : Process S A) (s : S) :
    OpenFuture (Becoming.Branching.keeping P s) (fun g => g = (fun u => u = s)) s :=
  (keeps_iff_openFuture_singleton (Becoming.Branching.keeping P s) s).mp
    Becoming.Branching.keeping_keeps

/-- **Greatest Open-Future Sub-Process (`keeping_greatest_openFuture`, `0` axioms):**
Every sub-process `Q` of `P` satisfying singleton `OpenFuture` for `s` takes, along its course
from `s`, only steps of `Becoming.Branching.keeping P s`. -/
theorem keeping_greatest_openFuture {S : Type u} {A : Type v} {P Q : Process S A} {s : S}
    (sub : Becoming.Branching.SubProcess Q P)
    (hOpen : OpenFuture Q (fun g => g = (fun u => u = s)) s)
    {x y : S} {a : A} (from_s : Reach Q s x) (step : Q.step x a y) :
    (Becoming.Branching.keeping P s).step x a y :=
  Becoming.Branching.keeping_greatest sub
    ((keeps_iff_openFuture_singleton Q s).mpr hOpen) from_s step

/-- **No Reachable Junctures Under Singleton `OpenFuture` (`no_juncture_of_openFuture_singleton`, `0` axioms):**
Whenever `OpenFuture P (fun g => g = (fun u => u = s)) s` holds, no state reachable from `s` in `P`
is a `Becoming.Branching.Juncture P s`. -/
theorem no_juncture_of_openFuture_singleton {S : Type u} {A : Type v} {P : Process S A} {s : S}
    (hOpen : OpenFuture P (fun g => g = (fun u => u = s)) s) {x : S} (from_s : Reach P s x) :
    ¬ Becoming.Branching.Juncture P s x :=
  Becoming.Branching.no_juncture_of_keeps
    ((keeps_iff_openFuture_singleton P s).mpr hOpen) from_s

/-- Contrapositive juncture obstruction: any reachable juncture for `s` refutes singleton
`OpenFuture` for `P`, whereas restricting to `Becoming.Branching.keeping P s` restores it. -/
theorem juncture_blocks_openFuture_singleton {S : Type u} {A : Type v} {P : Process S A} {s x : S}
    (from_s : Reach P s x) (hJunc : Becoming.Branching.Juncture P s x) :
    ¬ OpenFuture P (fun g => g = (fun u => u = s)) s ∧
      OpenFuture (Becoming.Branching.keeping P s) (fun g => g = (fun u => u = s)) s :=
  ⟨fun hOpen => no_juncture_of_openFuture_singleton hOpen from_s hJunc, keeping_openFuture P s⟩

end OpenFuturePreservation

end ConstructiveSynthesis.ReflectiveCapture
