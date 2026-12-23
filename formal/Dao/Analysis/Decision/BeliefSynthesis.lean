import Dao.Core.Kernel.BeliefFilter
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.JointKernel
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.Unfolding
import Dao.Core.Meta
import Mathlib.Data.Finset.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic

/-!
# Partial-Observation Belief Synthesis (`Dao.Analysis.Decision.BeliefSynthesis`)

Proved inside this model:
**Main theorem.** `winningBeliefIffSafePolicy`: the transition system, the observation map and the
guard are given. A set `B₀` of possible starting states lies in the greatest fixed point
`WinningBelief G` iff some policy that chooses from the observation history alone keeps every
compatible run inside the guard and never stuck.

- `memFinWinningBeliefIff`: for finite types, a finite iteration computes the same sets.
- `finiteExecSynthesis`: for finite types, a winning start gives an executable policy.
- `rememberingAddsNothing`: when earlier readings rule out nothing that the present reading leaves
  open, a policy that remembers them keeps the guard from all the states with a given reading exactly
  when that reading alone is enough to choose safely (`CanKeep`). `rememberingCanHelp` is a case where
  remembering succeeds and the present reading is not enough.

External assumptions & scope (DE-30):
- Split from the former `Synthesis.lean` (§5).
- Standard Mathlib axioms only (`0 sorryAx`).

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Decision`).
-/

namespace Dao.Analysis.Decision.BeliefSynthesis

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint

/-! ## 5. Partial-Observation Belief Synthesis -/

universe u v w

/-- A partial-observation transition system with invariant predicate `Guard`. -/
structure ObsTransitionSystem (X : Type u) (Act : Type v) (Obs : Type w) where
  Step : X → Act → X → Prop
  obs : X → Obs
  Guard : X → Prop

/-- Anti-deadlock admissibility: action `a` admits at least one successor from every state in `B`. -/
def AdmissibleAct {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B : Set X) (a : Act) : Prop :=
  ∀ x ∈ B, ∃ x', G.Step x a x'

theorem admissibleActMono {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₁ B₂ : Set X} {a : Act}
    (hsub : B₁ ⊆ B₂) (hadm : AdmissibleAct G B₂ a) : AdmissibleAct G B₁ a :=
  fun x hx => hadm x (hsub hx)

/-- Belief update along action `a` and resulting observation `o`. -/
def beliefNext {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B : Set X) (a : Act) (o : Obs) : Set X :=
  { x' | G.obs x' = o ∧ ∃ x ∈ B, G.Step x a x' }

theorem beliefNextMono {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂) (a : Act) (o : Obs) :
    beliefNext G B₁ a o ⊆ beliefNext G B₂ a o :=
  fun _ ⟨ho, x, hx, hstep⟩ => ⟨ho, x, hsub hx, hstep⟩

theorem beliefNonemptyOfBeliefNextNonempty {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B : Set X} {a : Act} {o : Obs}
    (hne : (beliefNext G B a o).Nonempty) : B.Nonempty := by
  obtain ⟨_, _, x, hx, _⟩ := hne
  exact ⟨x, hx⟩

/-- Belief-space one-step guard operator on sets of belief states. -/
def guardOp {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (W : Set (Set X)) : Set (Set X) :=
  { B | (∀ x ∈ B, G.Guard x) ∧
        ∃ a : Act, AdmissibleAct G B a ∧
          ∀ o : Obs, (beliefNext G B a o).Nonempty → beliefNext G B a o ∈ W }

theorem guardOpMono {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) : Monotone (guardOp G) := by
  intro _ _ hW _ ⟨hguard, a, hadm, hnext⟩
  exact ⟨hguard, a, hadm, fun o hne => hW (hnext o hne)⟩

/-- Monotone order homomorphism packaging `guardOp G` for Knaster–Tarski. -/
def guardOrderHom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) : Set (Set X) →o Set (Set X) :=
  ⟨guardOp G, guardOpMono G⟩

/-- Greatest fixed point of the belief-space guard operator. -/
def WinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) : Set (Set X) :=
  OrderHom.gfp (guardOrderHom G)

/-- 信念算子的两种最大不动点都由它的后不动集取并而成。 -/
theorem winningBeliefIffCoreGfp {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B : Set X) :
    B ∈ WinningBelief G ↔ Gfp (fun W B' => B' ∈ guardOp G W) B :=
  Iff.rfl

theorem winningBeliefUnfold {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) :
    WinningBelief G = guardOp G (WinningBelief G) :=
  (OrderHom.map_gfp (guardOrderHom G)).symm

theorem postfixedSubsetWinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {W : Set (Set X)}
    (hpost : W ⊆ guardOp G W) : W ⊆ WinningBelief G :=
  OrderHom.le_gfp (guardOrderHom G) hpost

theorem winningBeliefGuard {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B : Set X} (hB : B ∈ WinningBelief G) :
    ∀ x ∈ B, G.Guard x := by
  rw [winningBeliefUnfold] at hB
  exact hB.1

/-- Pure observation-history policy choosing actions solely from observed history `List Obs`. -/
abbrev ObsPolicy (Obs : Type w) (Act : Type v) : Type (max w v) :=
  List Obs → Act

/-- Operational execution relation under observation-history policy `π` from initial belief `B₀`. -/
inductive ObsRun {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    List Obs → X → Prop where
  | init {x₀ : X} : x₀ ∈ B₀ → ObsRun G B₀ π [] x₀
  | step {hist : List Obs} {x x' : X} :
      ObsRun G B₀ π hist x → G.Step x (π hist) x' →
      ObsRun G B₀ π (hist ++ [G.obs x']) x'

/-- Policy `π` preserves `G.Guard` and avoids deadlock along every compatible observation run
from initial belief `B₀`. -/
def GuardPreserving {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) : Prop :=
  ∀ hist x, ObsRun G B₀ π hist x → G.Guard x ∧ ∃ x', G.Step x (π hist) x'

def beliefFrom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (π : ObsPolicy Obs Act) :
    List Obs → Set X → List Obs → Set X
  | _, B, [] => B
  | pre, B, o :: rest => beliefFrom G π (pre ++ [o]) (beliefNext G B (π pre) o) rest

def beliefAlong {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (hist : List Obs) : Set X :=
  beliefFrom G π [] B₀ hist

theorem beliefFromAppend {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (π : ObsPolicy Obs Act) (xs ys : List Obs) :
    ∀ (pre : List Obs) (B : Set X),
      beliefFrom G π pre B (xs ++ ys) =
        beliefFrom G π (pre ++ xs) (beliefFrom G π pre B xs) ys := by
  induction xs with
  | nil =>
    intro pre B
    simp [beliefFrom]
  | cons o xs ih =>
    intro pre B
    simp only [List.cons_append, beliefFrom]
    rw [ih (pre ++ [o]) (beliefNext G B (π pre) o), List.append_assoc]
    rfl

theorem beliefAlongNil {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    beliefAlong G B₀ π [] = B₀ := rfl

theorem beliefAlongSnoc {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (hist : List Obs) (o : Obs) :
    beliefAlong G B₀ π (hist ++ [o]) = beliefNext G (beliefAlong G B₀ π hist) (π hist) o := by
  unfold beliefAlong
  rw [beliefFromAppend]
  simp [beliefFrom]

theorem memBeliefAlongIffObsRun {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (hist : List Obs) (x : X) :
    x ∈ beliefAlong G B₀ π hist ↔ ObsRun G B₀ π hist x := by
  constructor
  · induction hist using List.reverseRecOn generalizing x with
    | nil =>
      intro hx
      rw [beliefAlongNil] at hx
      exact ObsRun.init hx
    | append_singleton hist o ih =>
      intro hx'
      rw [beliefAlongSnoc] at hx'
      obtain ⟨ho, x₀, hx₀, hstep⟩ := hx'
      rw [← ho]
      exact ObsRun.step (ih x₀ hx₀) hstep
  · intro hrun
    induction hrun with
    | init hx₀ =>
      rw [beliefAlongNil]
      exact hx₀
    | step _ hstep ih =>
      rw [beliefAlongSnoc]
      exact ⟨rfl, _, ih, hstep⟩

noncomputable def chooseWinningAct {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B : Set X) : Act :=
  @dite _ (B ∈ WinningBelief G) (Classical.propDecidable _)
    (fun h => Classical.choose ((winningBeliefUnfold G ▸ h : B ∈ guardOp G (WinningBelief G)).2))
    (fun _ => fallback)

theorem chooseWinningActSpec {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act)
    {B : Set X} (hB : B ∈ WinningBelief G) :
    AdmissibleAct G B (chooseWinningAct G fallback B) ∧
      ∀ o : Obs, (beliefNext G B (chooseWinningAct G fallback B) o).Nonempty →
        beliefNext G B (chooseWinningAct G fallback B) o ∈ WinningBelief G := by
  unfold chooseWinningAct
  rw [dif_pos hB]
  exact Classical.choose_spec ((winningBeliefUnfold G ▸ hB : B ∈ guardOp G (WinningBelief G)).2)

noncomputable def trackBeliefFrom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) : Set X → List Obs → Set X
  | B, [] => B
  | B, o :: rest => trackBeliefFrom G fallback (beliefNext G B (chooseWinningAct G fallback B) o) rest

theorem trackBeliefFromAppend {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (xs ys : List Obs) :
    ∀ B : Set X,
      trackBeliefFrom G fallback B (xs ++ ys) =
        trackBeliefFrom G fallback (trackBeliefFrom G fallback B xs) ys := by
  induction xs with
  | nil => intro B; rfl
  | cons o xs ih =>
    intro B
    simp only [List.cons_append, trackBeliefFrom]
    exact ih (beliefNext G B (chooseWinningAct G fallback B) o)

noncomputable def synthBelief {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B₀ : Set X)
    (hist : List Obs) : Set X :=
  trackBeliefFrom G fallback B₀ hist

noncomputable def synthPolicy {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B₀ : Set X) : ObsPolicy Obs Act :=
  fun hist => chooseWinningAct G fallback (synthBelief G fallback B₀ hist)

theorem synthBeliefSnoc {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B₀ : Set X)
    (hist : List Obs) (o : Obs) :
    synthBelief G fallback B₀ (hist ++ [o]) =
      beliefNext G (synthBelief G fallback B₀ hist) (synthPolicy G fallback B₀ hist) o := by
  unfold synthBelief synthPolicy
  rw [trackBeliefFromAppend]
  rfl

theorem beliefAlongSynthPolicy {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B₀ : Set X) (hist : List Obs) :
    beliefAlong G B₀ (synthPolicy G fallback B₀) hist = synthBelief G fallback B₀ hist := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist o ih => rw [beliefAlongSnoc, synthBeliefSnoc, ih]

theorem synthBeliefMemWinningOfNonempty {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act)
    {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    ∀ hist : List Obs, (synthBelief G fallback B₀ hist).Nonempty →
      synthBelief G fallback B₀ hist ∈ WinningBelief G := by
  intro hist
  induction hist using List.reverseRecOn with
  | nil => intro _; exact hB₀
  | append_singleton hist o ih =>
    intro hne
    rw [synthBeliefSnoc] at hne ⊢
    have hprevNe : (synthBelief G fallback B₀ hist).Nonempty :=
      beliefNonemptyOfBeliefNextNonempty hne
    have hprevWin : synthBelief G fallback B₀ hist ∈ WinningBelief G := ih hprevNe
    exact (chooseWinningActSpec G fallback hprevWin).2 o hne

/-- Closed-loop `Dao.Core.Kernel.Unfolding.Process` pairing observation history `List Obs` with state `X`. -/
def closedLoopProcess {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (π : ObsPolicy Obs Act) :
    Process (List Obs × X) Unit where
  step s _ s' := G.Step s.2 (π s.1) s'.2 ∧ s'.1 = s.1 ++ [G.obs s'.2]

/-- 合成信念包含实际状态的闭环不变量，同时保证守卫成立且闭环还能走一步。 -/
theorem synthPolicyClosedLoopCert {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act)
    {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    let P := closedLoopProcess G (synthPolicy G fallback B₀)
    ViabilityCert P (fun p => G.Guard p.2 ∧ ∃ q, P.step p () q)
      (fun p => p.2 ∈ synthBelief G fallback B₀ p.1) := by
  intro P
  constructor
  · intro p hx
    have hwin := synthBeliefMemWinningOfNonempty G fallback hB₀ p.1 ⟨p.2, hx⟩
    obtain ⟨x', hstep⟩ := (chooseWinningActSpec G fallback hwin).1 p.2 hx
    exact ⟨winningBeliefGuard hwin p.2 hx, (p.1 ++ [G.obs x'], x'), hstep, rfl⟩
  · intro s _ t hstep hx
    rw [hstep.2, synthBeliefSnoc]
    exact ⟨rfl, s.2, hx, hstep.1⟩

theorem synthPolicyGuardPreserving {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act)
    {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    GuardPreserving G B₀ (synthPolicy G fallback B₀) := by
  let P := closedLoopProcess G (synthPolicy G fallback B₀)
  have cert := synthPolicyClosedLoopCert G fallback hB₀
  intro hist x hrun
  have hreach : ∃ x₀ ∈ B₀, Reach P ([], x₀) (hist, x) := by
    induction hrun with
    | init hx => exact ⟨_, hx, Reach.refl P _⟩
    | step _ hstep ih =>
      obtain ⟨x₀, hx₀, hr⟩ := ih
      exact ⟨x₀, hx₀, hr.trans (Reach.ofStep (a := ()) ⟨hstep, rfl⟩)⟩
  obtain ⟨_, hx₀, hr⟩ := hreach
  obtain ⟨hg, q, hstep⟩ := cert.kernel (s := ([], _)) hx₀ _ hr
  exact ⟨hg, q.2, hstep.1⟩

/-- **Partial-Observation Belief Synthesis (`winningBeliefIffSafePolicy`, P4 construction):**
refines `Dao.Core.Kernel.Fixpoint.kernelIffGfp`: an initial belief `B₀` lies in the Knaster–Tarski
greatest fixed point `WinningBelief G` if and only if there exists a pure observation-history
policy `π : ObsPolicy Obs Act` satisfying `GuardPreserving G B₀ π`. -/
@[pillar P4 construction, refines Dao.Core.Kernel.Fixpoint.kernelIffGfp]
theorem winningBeliefIffSafePolicy {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) :
    B₀ ∈ WinningBelief G ↔ ∃ π : ObsPolicy Obs Act, GuardPreserving G B₀ π := by
  constructor
  · intro hB₀
    obtain ⟨fallback, _, _⟩ := ((winningBeliefUnfold G).subset hB₀).2
    exact ⟨synthPolicy G fallback B₀, synthPolicyGuardPreserving G fallback hB₀⟩
  · rintro ⟨π, hsafe⟩
    let W : Set (Set X) := { B | ∃ hist : List Obs, B = beliefAlong G B₀ π hist }
    have hpost : W ⊆ guardOp G W := by
      rintro B ⟨hist, rfl⟩
      refine ⟨fun x hx => (hsafe hist x ((memBeliefAlongIffObsRun G B₀ π hist x).mp hx)).1,
        π hist,
        fun x hx => (hsafe hist x ((memBeliefAlongIffObsRun G B₀ π hist x).mp hx)).2,
        fun o _ => ⟨hist ++ [o], (beliefAlongSnoc G B₀ π hist o).symm⟩⟩
    apply (winningBeliefIffCoreGfp G B₀).mpr
    exact gfpGreatest (K := W) (fun _ hB => hpost hB) B₀ ⟨[], rfl⟩

theorem existsRunOfNonblockingInvariant {S : Type u}
    {P : Process S Unit} {K : S → Prop}
    (hinv : Invariant P K) (hstep : ∀ s, K s → ∃ s', P.step s () s')
    {s₀ : S} (hs₀ : K s₀) :
    ∃ r : Run P, r.state 0 = s₀ ∧ ∀ n, K (r.state n) := by
  let nextSub : { s : S // K s } → { s : S // K s } := fun p =>
    let s' := Classical.choose (hstep p.1 p.2)
    have hps : P.step p.1 () s' := Classical.choose_spec (hstep p.1 p.2)
    ⟨s', hinv p.1 () s' hps p.2⟩
  let seq : ℕ → { s : S // K s } := Nat.rec ⟨s₀, hs₀⟩ (fun _ cur => nextSub cur)
  refine ⟨⟨fun n => (seq n).1, fun _ => (), fun n => ?_⟩, rfl, fun n => (seq n).2⟩
  exact Classical.choose_spec (hstep (seq n).1 (seq n).2)

theorem guardPreservingClosedLoopCert {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} {π : ObsPolicy Obs Act}
    (hsafe : GuardPreserving G B₀ π) :
    ViabilityCert (closedLoopProcess G π)
      (fun p => G.Guard p.2) (fun p => ObsRun G B₀ π p.1 p.2) := by
  refine ⟨fun p hp => (hsafe p.1 p.2 hp).1, fun s _ s' hstep hs => ?_⟩
  rcases hstep with ⟨hgstep, hhist⟩
  rw [hhist]
  exact ObsRun.step hs hgstep

/-- Every belief in `WinningBelief G` induces a closed-loop `ViabilityKernel`, `Gfp` certificate
via `kernelIffGfp`, and infinite guarded `Run`. -/
theorem winningBeliefClosedLoopKernel {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    ∃ π : ObsPolicy Obs Act,
      (∀ x₀ ∈ B₀, ViabilityKernel (closedLoopProcess G π) (fun p => G.Guard p.2) ([], x₀) ∧
        Gfp (guardBoxOp (stepRel (closedLoopProcess G π)) (fun p => G.Guard p.2)) ([], x₀)) ∧
      (∀ x₀ ∈ B₀, ∃ r : Run (closedLoopProcess G π),
        r.state 0 = ([], x₀) ∧ ∀ n, G.Guard (r.state n).2) := by
  obtain ⟨fallback, _, _⟩ := ((winningBeliefUnfold G).subset hB₀).2
  let π := synthPolicy G fallback B₀
  have cert := synthPolicyClosedLoopCert G fallback hB₀
  refine ⟨π, fun x₀ hx₀ => ?_, fun x₀ hx₀ => ?_⟩
  · have hk : ViabilityKernel (closedLoopProcess G π) (fun p => G.Guard p.2) ([], x₀) :=
      fun t ht => (cert.kernel (s := ([], x₀)) hx₀ t ht).1
    exact ⟨hk, kernelIffGfp.mp hk⟩
  · obtain ⟨r, hr0, hrK⟩ := existsRunOfNonblockingInvariant cert.closed
      (fun s hs => (cert.within s hs).2) (s₀ := ([], x₀)) hx₀
    exact ⟨r, hr0, fun n => (cert.within (r.state n) (hrK n)).1⟩

/-! ### `Core.JointKernel` Bridge (`KnowsAlways` / `JointKernel` on Belief-Consistent Histories) -/

/-- States reachable along observation histories consistent with `ObsRun G B₀ π`. -/
abbrev ObsRunState {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    Type (max u w) :=
  { p : List Obs × X // ObsRun G B₀ π p.1 p.2 }

/-- Closed-loop `Dao.Core.Kernel.Unfolding.Process` restricted to `ObsRunState G B₀ π`. -/
def obsRunProcess {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    Process (ObsRunState G B₀ π) Unit where
  step s _ s' := G.Step s.1.2 (π s.1.1) s'.1.2 ∧ s'.1.1 = s.1.1 ++ [G.obs s'.1.2]

/-- Live guard predicate on `ObsRunState G B₀ π`: guard holds and a closed-loop step exists. -/
def obsRunLiveGuard {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (s : ObsRunState G B₀ π) : Prop :=
  G.Guard s.1.2 ∧ Dao.Core.Kernel.JointKernel.CanStep (obsRunProcess G B₀ π) s

private theorem obsRunReachOfObsRun {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} {π : ObsPolicy Obs Act}
    {hist : List Obs} {x : X} (hrun : ObsRun G B₀ π hist x) :
    ∃ (x₀ : X) (hx₀ : x₀ ∈ B₀),
      Reach (obsRunProcess G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩ ⟨(hist, x), hrun⟩ := by
  induction hrun with
  | init hx₀ => exact ⟨_, hx₀, Reach.refl _ _⟩
  | @step hist x x' hprev hstep ih =>
    obtain ⟨x₀, hx₀, hr⟩ := ih
    exact ⟨x₀, hx₀, hr.trans (Reach.ofStep (a := ()) ⟨hstep, rfl⟩)⟩

private theorem obsRunOfClosedLoopTrace {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} {π : ObsPolicy Obs Act}
    {s p : List Obs × X} {l : List Unit} (htr : Trace (closedLoopProcess G π) s l p)
    (hs : ObsRun G B₀ π s.1 s.2) : ObsRun G B₀ π p.1 p.2 := by
  induction htr with
  | nil _ => exact hs
  | cons hstep _ ih =>
    rcases hstep with ⟨hgstep, hhist⟩
    exact ih (hhist ▸ ObsRun.step hs hgstep)

private theorem reachClosedLoopOfObsRunReach {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} {π : ObsPolicy Obs Act}
    {s t : ObsRunState G B₀ π} (hr : Reach (obsRunProcess G B₀ π) s t) :
    Reach (closedLoopProcess G π) s.1 t.1 := by
  rcases hr with ⟨l, tr⟩
  induction tr with
  | nil _ => exact Reach.refl _ _
  | cons hstep _ ih => exact Reach.trans (Reach.ofStep (a := ()) hstep) ih

/-- `GuardPreserving G B₀ π` is equivalent to every initial belief state lying in the
`Core.JointKernel` of `obsRunProcess G B₀ π` read through its observation-history window `s ↦ s.1.1`. -/
theorem guardPreservingIffObsRunJointKernel {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    GuardPreserving G B₀ π ↔
      ∀ x₀ (hx₀ : x₀ ∈ B₀),
        Dao.Core.Kernel.JointKernel.JointKernel (obsRunProcess G B₀ π)
          (fun s => s.1.1) (obsRunLiveGuard G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩ := by
  constructor
  · intro hsafe x₀ hx₀
    let P := obsRunProcess G B₀ π
    let q : ObsRunState G B₀ π → List Obs := fun s => s.1.1
    let guard := obsRunLiveGuard G B₀ π
    have cert : ViabilityCert P guard (fun _ => True) := by
      refine ⟨fun s _ => ?_, fun _ _ _ _ _ => trivial⟩
      obtain ⟨hg, x', hstep⟩ := hsafe s.1.1 s.1.2 s.2
      exact ⟨hg, (), ⟨(s.1.1 ++ [G.obs x'], x'), ObsRun.step s.2 hstep⟩, hstep, rfl⟩
    have hCl : Dao.Core.Kernel.Observation.Closed (fun a b => q a = q b) (fun _ => True) :=
      fun _ _ _ _ => trivial
    exact Dao.Core.Kernel.JointKernel.jointKernelLargest cert hCl ⟨([], x₀), ObsRun.init hx₀⟩ trivial
  · intro hJoint hist x hrun
    obtain ⟨x₀, hx₀, hr⟩ := obsRunReachOfObsRun hrun
    have hKern := Dao.Core.Kernel.JointKernel.jointKernelSubKernel
      (obsRunProcess G B₀ π) (fun s => s.1.1) (obsRunLiveGuard G B₀ π) _ (hJoint x₀ hx₀)
    obtain ⟨hg, _, s', hstep, _⟩ := hKern ⟨(hist, x), hrun⟩ hr
    exact ⟨hg, s'.1.2, hstep⟩

/-- **Bridge (`winningBeliefIffJointKernel`):**
`B₀ ∈ WinningBelief G` iff there exists an observation-history policy `π` placing every
initial belief state in `Core.JointKernel` for `obsRunProcess G B₀ π` through the history window. -/
theorem winningBeliefIffJointKernel {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) :
    B₀ ∈ WinningBelief G ↔
      ∃ π : ObsPolicy Obs Act, ∀ x₀ (hx₀ : x₀ ∈ B₀),
        Dao.Core.Kernel.JointKernel.JointKernel (obsRunProcess G B₀ π)
          (fun s => s.1.1) (obsRunLiveGuard G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩ :=
  (winningBeliefIffSafePolicy G B₀).trans
    (exists_congr fun π => guardPreservingIffObsRunJointKernel G B₀ π)

/-- **Bridge (`winningBeliefIffKnowsAlways`):**
`B₀ ∈ WinningBelief G` iff there exists an observation-history policy `π` placing every
initial belief state in `Kernel.JointKernel.KnowsAlways` through the history window. -/
theorem winningBeliefIffKnowsAlways {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) :
    B₀ ∈ WinningBelief G ↔
      ∃ π : ObsPolicy Obs Act, ∀ x₀ (hx₀ : x₀ ∈ B₀),
        Dao.Core.Kernel.JointKernel.KnowsAlways (obsRunProcess G B₀ π)
          (fun s => s.1.1) (obsRunLiveGuard G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩ := by
  rw [winningBeliefIffJointKernel]
  constructor
  · rintro ⟨π, hJoint⟩
    refine ⟨π, fun x₀ hx₀ => ?_⟩
    have h4 := Dao.Core.Kernel.JointKernel.fourLevels (obsRunProcess G B₀ π)
      (fun s => s.1.1) (obsRunLiveGuard G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩
    exact h4.2.1 (h4.1 (hJoint x₀ hx₀))
  · rintro ⟨π, hKnows⟩
    refine ⟨π, (guardPreservingIffObsRunJointKernel G B₀ π).mp ?_⟩
    intro hist x hrun
    obtain ⟨x₀, hx₀, hr⟩ := obsRunReachOfObsRun hrun
    have hKern := (Dao.Core.Kernel.JointKernel.knowsAlwaysCert (obsRunProcess G B₀ π)
      (fun s => s.1.1) (obsRunLiveGuard G B₀ π)).1 _ (hKnows x₀ hx₀)
    obtain ⟨hg, _, s', hstep, _⟩ := hKern ⟨(hist, x), hrun⟩ hr
    exact ⟨hg, s'.1.2, hstep⟩

/-- Every winning belief `B₀ ∈ WinningBelief G` yields a policy `π` where all four levels of
`Kernel.JointKernel.fourLevels` hold at every `x₀ ∈ B₀`, `ViabilityKernel` is fiber-closed
(`jointKernelExactIff`), the observed-process kernel (`jointKernelIffObservedKernel`) holds for
observable history invariants, and `closedLoopProcess G π` is viable (`ViabilityKernel`). -/
theorem winningBeliefJointKernelBridge {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    ∃ π : ObsPolicy Obs Act,
      let P := obsRunProcess G B₀ π
      let q : ObsRunState G B₀ π → List Obs := fun s => s.1.1
      let guard := obsRunLiveGuard G B₀ π
      (∀ x₀ (hx₀ : x₀ ∈ B₀),
        let s₀ : ObsRunState G B₀ π := ⟨([], x₀), ObsRun.init hx₀⟩
        Dao.Core.Kernel.JointKernel.JointKernel P q guard s₀ ∧
        ViabilityKernel P (Dao.Core.Kernel.JointKernel.KnowsAlways P q guard) s₀ ∧
        Dao.Core.Kernel.JointKernel.KnowsAlways P q guard s₀ ∧
        ViabilityKernel P guard s₀ ∧
        ViabilityKernel (Dao.Core.Kernel.JointKernel.observedProcess P q) (fun _ => True) [] ∧
        ViabilityKernel (closedLoopProcess G π) (fun p => G.Guard p.2) ([], x₀)) ∧
      Dao.Core.Kernel.Observation.Closed (fun a b => q a = q b) (ViabilityKernel P guard) := by
  obtain ⟨π, hJoint⟩ := (winningBeliefIffJointKernel G B₀).mp hB₀
  refine ⟨π, ?_, ?_⟩
  · dsimp only
    intro x₀ hx₀
    let P := obsRunProcess G B₀ π
    let q : ObsRunState G B₀ π → List Obs := fun s => s.1.1
    let guard := obsRunLiveGuard G B₀ π
    let s₀ : ObsRunState G B₀ π := ⟨([], x₀), ObsRun.init hx₀⟩
    have hj : Dao.Core.Kernel.JointKernel.JointKernel P q guard s₀ := hJoint x₀ hx₀
    have h4 := Dao.Core.Kernel.JointKernel.fourLevels P q guard s₀
    have hvk : ViabilityKernel P guard s₀ :=
      Dao.Core.Kernel.JointKernel.jointKernelSubKernel P q guard s₀ hj
    have hObs : ViabilityKernel (Dao.Core.Kernel.JointKernel.observedProcess P q) (fun _ => True) [] :=
      (Dao.Core.Kernel.JointKernel.jointKernelIffObservedKernel P q (fun _ => True) s₀).mp
        (fun _ _ => trivial)
    have hClosedLoop : ViabilityKernel (closedLoopProcess G π) (fun p => G.Guard p.2) ([], x₀) := by
      intro p hr
      have hsafe := (guardPreservingIffObsRunJointKernel G B₀ π).mpr hJoint
      have hrun : ObsRun G B₀ π p.1 p.2 := by
        rcases hr with ⟨l, tr⟩
        exact obsRunOfClosedLoopTrace tr (ObsRun.init hx₀)
      exact (hsafe p.1 p.2 hrun).1
    exact ⟨hj, h4.1 hj, h4.2.1 (h4.1 hj), hvk, hObs, hClosedLoop⟩
  · refine (Dao.Core.Kernel.JointKernel.jointKernelExactIff (obsRunProcess G B₀ π)
      (fun s => s.1.1) (obsRunLiveGuard G B₀ π)).mp ?_
    intro s _
    have hsafe := (guardPreservingIffObsRunJointKernel G B₀ π).mpr hJoint
    let P := obsRunProcess G B₀ π
    have cert : ViabilityCert P (obsRunLiveGuard G B₀ π) (fun _ => True) := by
      refine ⟨fun u _ => ?_, fun _ _ _ _ _ => trivial⟩
      obtain ⟨hg, x', hstep⟩ := hsafe u.1.1 u.1.2 u.2
      exact ⟨hg, (), ⟨(u.1.1 ++ [G.obs x'], x'), ObsRun.step u.2 hstep⟩, hstep, rfl⟩
    exact Dao.Core.Kernel.JointKernel.jointKernelLargest cert (fun _ _ _ _ => trivial) s trivial

/-! ### Computable Finite-State Belief Stabilization (`≤ 2 ^ |X|` Steps) -/

def allBeliefs (X : Type u) [Fintype X] : Finset (Finset X) :=
  (Finset.univ : Finset X).powerset

theorem cardAllBeliefs (X : Type u) [Fintype X] :
    (allBeliefs X).card = 2 ^ Fintype.card X := by
  unfold allBeliefs
  rw [Finset.card_powerset, Finset.card_univ]

def finBeliefNext {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [∀ x a x', Decidable (G.Step x a x')]
    (B : Finset X) (a : Act) (o : Obs) : Finset X :=
  Finset.univ.filter (fun x' => G.obs x' = o ∧ ∃ x ∈ B, G.Step x a x')

theorem coeFinBeliefNext {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [∀ x a x', Decidable (G.Step x a x')]
    (B : Finset X) (a : Act) (o : Obs) :
    (finBeliefNext G B a o : Set X) = beliefNext G (B : Set X) a o := by
  ext x'
  simp [finBeliefNext, beliefNext]

abbrev FinAdmissibleAct {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B : Finset X) (a : Act) : Prop :=
  ∀ x ∈ B, ∃ x' : X, G.Step x a x'

abbrev FinGoodAct {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [∀ x a x', Decidable (G.Step x a x')]
    (W : Finset (Finset X)) (B : Finset X) (a : Act) : Prop :=
  FinAdmissibleAct G B a ∧ ∀ o : Obs, finBeliefNext G B a o ≠ ∅ → finBeliefNext G B a o ∈ W

def finGuardStep {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (W : Finset (Finset X)) : Finset (Finset X) :=
  (allBeliefs X).filter (fun B => (∀ x ∈ B, G.Guard x) ∧ ∃ a : Act, FinGoodAct G W B a)

theorem finGuardStepSubsetAllBeliefs {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (W : Finset (Finset X)) :
    finGuardStep G W ⊆ allBeliefs X :=
  Finset.filter_subset _ _

theorem finGuardStepMono {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {W₁ W₂ : Finset (Finset X)} (hsub : W₁ ⊆ W₂) :
    finGuardStep G W₁ ⊆ finGuardStep G W₂ := by
  intro B hB
  simp only [finGuardStep, Finset.mem_filter] at hB ⊢
  rcases hB with ⟨hmem, hguard, a, hadm, hnext⟩
  exact ⟨hmem, hguard, a, hadm, fun o hne => hsub (hnext o hne)⟩

def iterFinGuard {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ℕ → Finset (Finset X)
  | 0 => allBeliefs X
  | n + 1 => finGuardStep G (iterFinGuard G n)

theorem iterFinGuardAntitoneStep {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ∀ n : ℕ, iterFinGuard G (n + 1) ⊆ iterFinGuard G n
  | 0 => finGuardStepSubsetAllBeliefs G (allBeliefs X)
  | n + 1 => finGuardStepMono G (iterFinGuardAntitoneStep G n)

theorem iterFinGuardStationary {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {j : ℕ} (hfix : iterFinGuard G (j + 1) = iterFinGuard G j) :
    ∀ m : ℕ, iterFinGuard G (j + m) = iterFinGuard G j
  | 0 => rfl
  | m + 1 => by
    change finGuardStep G (iterFinGuard G (j + m)) = iterFinGuard G j
    rw [iterFinGuardStationary G hfix m]
    exact hfix

theorem iterFinGuardCardDrop {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ∀ k : ℕ, (∀ j < k, iterFinGuard G (j + 1) ≠ iterFinGuard G j) →
      (iterFinGuard G k).card + k ≤ (allBeliefs X).card
  | 0, _ => by simp [iterFinGuard]
  | k + 1, hne => by
    have hih : (iterFinGuard G k).card + k ≤ (allBeliefs X).card :=
      iterFinGuardCardDrop G k (fun j hj => hne j (Nat.lt_succ_of_lt hj))
    have hsub : iterFinGuard G (k + 1) ⊆ iterFinGuard G k := iterFinGuardAntitoneStep G k
    have hstrict : iterFinGuard G (k + 1) ⊂ iterFinGuard G k :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne k (Nat.lt_succ_self k)⟩
    have hlt : (iterFinGuard G (k + 1)).card < (iterFinGuard G k).card :=
      Finset.card_lt_card hstrict
    omega

def finWinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    Finset (Finset X) :=
  iterFinGuard G (2 ^ Fintype.card X)

theorem finGuardStepStabilizes {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    finGuardStep G (finWinningBelief G) = finWinningBelief G := by
  unfold finWinningBelief
  set N := 2 ^ Fintype.card X
  have hN : (allBeliefs X).card = N := cardAllBeliefs X
  by_cases h : ∃ j < N, iterFinGuard G (j + 1) = iterFinGuard G j
  · obtain ⟨j, hj, hfix⟩ := h
    have h1 : iterFinGuard G (j + (N - j)) = iterFinGuard G j :=
      iterFinGuardStationary G hfix (N - j)
    have h2 : iterFinGuard G (j + (N + 1 - j)) = iterFinGuard G j :=
      iterFinGuardStationary G hfix (N + 1 - j)
    have heq1 : j + (N - j) = N := Nat.add_sub_cancel' (Nat.le_of_lt hj)
    have heq2 : j + (N + 1 - j) = N + 1 := Nat.add_sub_cancel' (Nat.le_succ_of_le (Nat.le_of_lt hj))
    rw [heq1] at h1
    rw [heq2] at h2
    change iterFinGuard G (N + 1) = iterFinGuard G N
    exact h2.trans h1.symm
  · have hne : ∀ j < N, iterFinGuard G (j + 1) ≠ iterFinGuard G j :=
      fun j hj hfix => h ⟨j, hj, hfix⟩
    have hdrop : (iterFinGuard G N).card + N ≤ (allBeliefs X).card :=
      iterFinGuardCardDrop G N hne
    rw [hN] at hdrop
    have hcard0 : (iterFinGuard G N).card = 0 := by omega
    have hempty : iterFinGuard G N = ∅ := Finset.card_eq_zero.mp hcard0
    have hsub : iterFinGuard G (N + 1) ⊆ iterFinGuard G N := iterFinGuardAntitoneStep G N
    rw [hempty] at hsub
    change iterFinGuard G (N + 1) = iterFinGuard G N
    rw [hempty]
    exact Finset.subset_empty.mp hsub

theorem memIterFinGuardOfWinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ∀ (n : ℕ) (B : Finset X), (B : Set X) ∈ WinningBelief G → B ∈ iterFinGuard G n
  | 0, B, _ => by simp [iterFinGuard, allBeliefs]
  | n + 1, B, hB => by
    have hB' : (B : Set X) ∈ guardOp G (WinningBelief G) := by
      rwa [← winningBeliefUnfold]
    obtain ⟨hguard, a, hadm, hnext⟩ := hB'
    simp only [iterFinGuard, finGuardStep, Finset.mem_filter]
    refine ⟨by simp [allBeliefs], fun x hx => hguard x hx, a, hadm, fun o hne => ?_⟩
    have hneSet : (beliefNext G (B : Set X) a o).Nonempty := by
      rw [← coeFinBeliefNext G B a o]
      exact Finset.nonempty_iff_ne_empty.mpr hne
    have hwinNext : (finBeliefNext G B a o : Set X) ∈ WinningBelief G := by
      rw [coeFinBeliefNext]
      exact hnext o hneSet
    exact memIterFinGuardOfWinningBelief G n (finBeliefNext G B a o) hwinNext

theorem memFinWinningBeliefIff {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (B : Finset X) :
    B ∈ finWinningBelief G ↔ (B : Set X) ∈ WinningBelief G := by
  constructor
  · intro hB
    let W : Set (Set X) := { S | ∃ U ∈ finWinningBelief G, S = (U : Set X) }
    have hpost : W ⊆ guardOp G W := by
      rintro S ⟨U, hU, rfl⟩
      rw [← finGuardStepStabilizes G] at hU
      simp only [finGuardStep, Finset.mem_filter] at hU
      rcases hU with ⟨_, hguard, a, hadm, hnext⟩
      refine ⟨fun x hx => hguard x hx, a, hadm, fun o hne => ?_⟩
      have hneFin : finBeliefNext G U a o ≠ ∅ := by
        rw [← coeFinBeliefNext G U a o] at hne
        exact Finset.nonempty_iff_ne_empty.mp hne
      exact ⟨finBeliefNext G U a o, hnext o hneFin, (coeFinBeliefNext G U a o).symm⟩
    exact postfixedSubsetWinningBelief hpost ⟨B, hB, rfl⟩
  · intro hB
    exact memIterFinGuardOfWinningBelief G (2 ^ Fintype.card X) B hB

def execChooseAct {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (B : Finset X) : Act :=
  (acts.find? (fun a => decide (FinGoodAct G (finWinningBelief G) B a))).getD fallback

theorem execChooseActSpec {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {acts : List Act} (hacts : ∀ a : Act, a ∈ acts) (fallback : Act)
    {B : Finset X} (hB : B ∈ finWinningBelief G) :
    FinGoodAct G (finWinningBelief G) B (execChooseAct G acts fallback B) := by
  have hB' : B ∈ finGuardStep G (finWinningBelief G) := by
    rwa [finGuardStepStabilizes G]
  simp only [finGuardStep, Finset.mem_filter] at hB'
  obtain ⟨_, _, a₀, hgood₀⟩ := hB'
  unfold execChooseAct
  cases hfind : acts.find? (fun a => decide (FinGoodAct G (finWinningBelief G) B a)) with
  | none =>
    have hfalse := (List.find?_eq_none.mp hfind) a₀ (hacts a₀)
    exact absurd (decide_eq_true hgood₀) hfalse
  | some a =>
    have hdec := List.find?_some (p := fun x => decide (FinGoodAct G (finWinningBelief G) B x)) hfind
    simpa only [Option.getD_some] using of_decide_eq_true hdec

def execTrackBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) : Finset X → List Obs → Finset X
  | B, [] => B
  | B, o :: rest =>
    execTrackBelief G acts fallback (finBeliefNext G B (execChooseAct G acts fallback B) o) rest

theorem execTrackBeliefAppend {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (xs ys : List Obs) :
    ∀ B : Finset X,
      execTrackBelief G acts fallback B (xs ++ ys) =
        execTrackBelief G acts fallback (execTrackBelief G acts fallback B xs) ys := by
  induction xs with
  | nil => intro B; rfl
  | cons o xs ih =>
    intro B
    simp only [List.cons_append, execTrackBelief]
    exact ih (finBeliefNext G B (execChooseAct G acts fallback B) o)

def execSynthPolicy {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (B₀ : Finset X) : ObsPolicy Obs Act :=
  fun hist => execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)

theorem coeExecTrackBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (B₀ : Finset X) (hist : List Obs) :
    (execTrackBelief G acts fallback B₀ hist : Set X) =
      beliefAlong G (B₀ : Set X) (execSynthPolicy G acts fallback B₀) hist := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist o ih =>
    rw [execTrackBeliefAppend, beliefAlongSnoc, ← ih]
    simpa [execTrackBelief, execSynthPolicy] using
      coeFinBeliefNext G (execTrackBelief G acts fallback B₀ hist)
        (execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)) o

theorem execTrackBeliefMemFinWinningOfNonempty {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {acts : List Act} (hacts : ∀ a : Act, a ∈ acts) (fallback : Act)
    {B₀ : Finset X} (hB₀ : B₀ ∈ finWinningBelief G) :
    ∀ hist : List Obs, (execTrackBelief G acts fallback B₀ hist).Nonempty →
      execTrackBelief G acts fallback B₀ hist ∈ finWinningBelief G := by
  intro hist
  induction hist using List.reverseRecOn with
  | nil => intro _; exact hB₀
  | append_singleton hist o ih =>
    intro hne
    rw [execTrackBeliefAppend] at hne ⊢
    change (finBeliefNext G (execTrackBelief G acts fallback B₀ hist)
      (execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)) o).Nonempty at hne
    have hprevNe : (execTrackBelief G acts fallback B₀ hist).Nonempty := by
      have hneSet : (beliefNext G (execTrackBelief G acts fallback B₀ hist : Set X)
          (execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)) o).Nonempty := by
        rw [← coeFinBeliefNext]
        exact hne
      exact beliefNonemptyOfBeliefNextNonempty hneSet
    have hprevWin : execTrackBelief G acts fallback B₀ hist ∈ finWinningBelief G := ih hprevNe
    exact (execChooseActSpec G hacts fallback hprevWin).2 o
      (Finset.nonempty_iff_ne_empty.mp hne)

/-- Executable finite-state policy synthesis stabilizing in at most `2 ^ Fintype.card X` steps. -/
theorem finiteExecSynthesis {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {acts : List Act} (hacts : ∀ a : Act, a ∈ acts) (fallback : Act)
    (B₀ : Finset X) :
    (B₀ : Set X) ∈ WinningBelief G →
      B₀ ∈ finWinningBelief G ∧
        GuardPreserving G (B₀ : Set X) (execSynthPolicy G acts fallback B₀) := by
  intro hwin
  have hB₀ : B₀ ∈ finWinningBelief G := (memFinWinningBeliefIff G B₀).mpr hwin
  refine ⟨hB₀, ?_⟩
  intro hist x hrun
  have hx : x ∈ execTrackBelief G acts fallback B₀ hist := by
    have hxSet : x ∈ (execTrackBelief G acts fallback B₀ hist : Set X) := by
      rw [coeExecTrackBelief]
      exact (memBeliefAlongIffObsRun G (B₀ : Set X)
        (execSynthPolicy G acts fallback B₀) hist x).mpr hrun
    exact hxSet
  have hcur : execTrackBelief G acts fallback B₀ hist ∈ finWinningBelief G :=
    execTrackBeliefMemFinWinningOfNonempty G hacts fallback hB₀ hist ⟨x, hx⟩
  have hcur' : execTrackBelief G acts fallback B₀ hist ∈ finGuardStep G (finWinningBelief G) := by
    rwa [finGuardStepStabilizes G]
  simp only [finGuardStep, Finset.mem_filter] at hcur'
  refine ⟨hcur'.2.1 x hx, ?_⟩
  exact (execChooseActSpec G hacts fallback hcur).1 x hx

/-! ### What remembering adds to the present reading

`OneOperator.CanKeep` lets someone choose who sees only the present reading. A policy here may use
every reading so far. Both start from all the states that have the present reading. -/

section Remembering

open Dao.Core.Kernel.OneOperator Dao.Core.Kernel.Unit
open Dao.Core.Kernel.BeliefFilter (RevFiberComm revealStepFn revealObsFn revealSafe
  revealHistoryPolicy)

variable {S : Type u} {A : Type v} {O : Type w}

/-- A unit, as a system watched through its window. -/
def watched (T : Triple S A O) : ObsTransitionSystem S A O := ⟨T.proc.step, T.window, T.guard⟩

/-- The states that have the same reading as `s`. -/
def lookAlikes (T : Triple S A O) (s : S) : Set S := {r | T.window s = T.window r}

/-- Whoever can choose safely by the present reading alone can also do so when remembering. -/
theorem canKeepWinning (T : Triple S A O) {s : S} (h : CanKeep T s) :
    lookAlikes T s ∈ WinningBelief (watched T) := by
  refine postfixedSubsetWinningBelief
    (W := {B | ∃ s, CanKeep T s ∧ ∀ r ∈ B, T.window s = T.window r}) ?_ ⟨s, h, fun _ hr => hr⟩
  rintro B ⟨s, hs, same⟩
  obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono T) s).mp hs
  refine ⟨fun x hx => (ok x (same x hx)).1, a, fun x hx => (ok x (same x hx)).2.1, ?_⟩
  rintro o ⟨t, ht, x, hx, st⟩
  exact ⟨t, (ok x (same x hx)).2.2 t st, fun r hr => ht.trans hr.1.symm⟩

/-- Remembering adds nothing when, for every action, any state that looks like an outcome of the
action from `s` is itself an outcome of that action from some state that looks like `s`: earlier
readings then rule out nothing that the present reading leaves open. This is about someone who starts
knowing only the present reading. One who starts knowing more may still do better. -/
theorem rememberingAddsNothing (T : Triple S A O)
    (rev : ∀ a, RevFiberComm (fun s t => T.proc.step s a t) T.window) (s : S) :
    CanKeep T s ↔ ∃ π : ObsPolicy O A, GuardPreserving (watched T) (lookAlikes T s) π := by
  rw [← winningBeliefIffSafePolicy]
  refine ⟨canKeepWinning T, fun h =>
    gfpGreatest (K := fun s => lookAlikes T s ∈ WinningBelief (watched T)) ?_ s h⟩
  intro s hs
  rw [winningBeliefUnfold] at hs
  obtain ⟨g, a, adm, nxt⟩ := hs
  refine ⟨a, fun r e => ⟨g r e, adm r e, fun t st => ?_⟩⟩
  have won := nxt (T.window t) ⟨t, rfl, r, e, st⟩
  have all : beliefNext (watched T) (lookAlikes T s) a (T.window t) = lookAlikes T t := by
    ext x
    refine ⟨fun hx => hx.1.symm, fun hx => ?_⟩
    obtain ⟨y, ey, sy⟩ := rev a r t x st hx
    exact ⟨hx.symm, y, e.trans ey, sy⟩
  rwa [all] at won

/-- The sign comes first and the choice later, at a reading that no longer shows the sign. -/
def signThenChoice : Triple Dao.Core.Kernel.BeliefFilter.RevealState
    Dao.Core.Kernel.BeliefFilter.RevealAct Dao.Core.Kernel.BeliefFilter.RevealObs :=
  ⟨⟨revealStepFn⟩, revealObsFn, revealSafe⟩

/-- There, someone who remembers the sign keeps the guard, and the present reading alone is not
enough to choose safely. In the same example every rule without memory fails, even one that counts
the steps: see the last theorem on it in `Dao.Core.Kernel.BeliefFilter`. -/
theorem rememberingCanHelp :
    ¬ CanKeep signThenChoice .start ∧
      ∃ π, GuardPreserving (watched signThenChoice) (lookAlikes signThenChoice .start) π := by
  constructor
  · intro h
    obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono signThenChoice) _).mp h
    obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono signThenChoice) _).mp
      ((ok .start rfl).2.2 .showZero trivial)
    obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono signThenChoice) _).mp
      ((ok .showZero rfl).2.2 .pickZero trivial)
    have lost : ¬ CanKeep signThenChoice .bad := fun hb => by
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono signThenChoice) _).mp hb
      exact (ok .bad rfl).1
    cases a with
    | actZero => exact lost ((ok .pickOne rfl).2.2 .bad trivial)
    | actOne => exact lost ((ok .pickZero rfl).2.2 .bad trivial)
  · refine ⟨revealHistoryPolicy, fun hist x run => ?_⟩
    have there : (hist = [] ∧ x = .start) ∨ (hist = [.zeroObs] ∧ x = .showZero) ∨
        (hist = [.oneObs] ∧ x = .showOne) ∨ (∃ l, hist = .zeroObs :: l ∧ x = .pickZero) ∨
        ∃ l, hist = .oneObs :: l ∧ x = .pickOne := by
      induction run with
      | init hx =>
        rename_i x
        cases x with
        | start => exact .inl ⟨rfl, rfl⟩
        | _ => exact nomatch hx
      | @step _ _ y _ st ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ <;>
          cases y <;> first
            | exact False.elim st
            | exact .inr (.inl ⟨rfl, rfl⟩)
            | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
            | exact .inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩)))
            | exact .inr (.inr (.inr (.inr ⟨_, rfl, rfl⟩)))
    rcases there with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
    · exact ⟨trivial, .showZero, trivial⟩
    · exact ⟨trivial, .pickZero, trivial⟩
    · exact ⟨trivial, .pickOne, trivial⟩
    · exact ⟨trivial, .pickZero, trivial⟩
    · exact ⟨trivial, .pickOne, trivial⟩

end Remembering

end Dao.Analysis.Decision.BeliefSynthesis
