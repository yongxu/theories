import WhenMemoriesCanBeIgnored

/-! One enabled invitation and one final ordinary attempt, also enabled now. Neither has priority. Each first move leaves a unique settlement. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

variable {μ : Field G} {a b : G}

def lastTwo (s : State G) (μ : Field G) (x y a b : G) : Place G :=
  ⟨s,μ,{(x,y)},[(a,b)]⟩

def firstInvite (s : State G) (μ : Field G) (x y a b : G) : Place G :=
  use {one s μ x y with agenda := [(a,b)]} a b []

def planFirst (s : State G) (μ : Field G) (x y a b : G) : Place G :=
  use (lastTwo s μ x y a b) a b []

def firstAgenda (s : State G) (μ : Field G) (x y a b : G) : Place G :=
  let t := planFirst s μ x y a b
  if (x,y) ≠ (a,b) ∧ enabled t.stock x y then use t x y [] else t

/-- A missed move at the end may produce a note. If no other
move remains, it cannot make itself available. -/
theorem justAttempted (s : State G) (μ : Field G) (a b : G) :
    closed (use ⟨s,μ,∅,[(a,b)]⟩ a b []) := by
  rw [stopped]
  refine ⟨rfl,?_⟩
  simp only [use]
  by_cases on : enabled s a b
  · simp [update,on]
  by_cases here : b ∈ s
  · simp [update,on,here,step]
  simp [update,on,here]

theorem initiated (on : enabled s x y) (P : Place G → Prop) :
    ensures (use (lastTwo s μ x y a b) x y [(a,b)]) P ↔ P (firstInvite s μ x y a b) := by
  simp only [use,lastTwo,consumed on]
  rw [sole rfl (by simp)]
  exact finalStop (justAttempted _ _ _ _)

theorem afterPlan (on : enabled s x y) (live : enabled s a b) (P : Place G → Prop) :
    ensures (planFirst s μ x y a b) P ↔ P (firstAgenda s μ x y a b) := by
  let t := planFirst s μ x y a b
  have mem (p : Call G) : p ∈ t.records ↔ p = (x,y) ∧ p ≠ (a,b) ∧ p.2 ≠ a*b := by
    simp [t,planFirst,lastTwo,use,update,live,and_left_comm,and_comm]
  have noAg : t.agenda = [] := rfl
  change ensures t P ↔ P (if (x,y) ≠ (a,b) ∧ enabled t.stock x y then use t x y [] else t)
  split
  next yes =>
    have diff : y ≠ a*b := by
      intro eq
      have hy : y ∈ step s a b := yes.2.2.1
      rw [step,if_pos live,eq,target] at hy
      exact hy (eq ▸ on.2.1)
    have owes : (x,y) ∈ t.records := (mem _).mpr ⟨rfl,yes.1,diff⟩
    have on : Next t (use t x y []) := .returnOf owes yes.2
    have done : closed (use t x y []) := by
      have only : t.records = {(x,y)} := by
        ext i
        rw [mem,mem_singleton]
        exact ⟨And.left,fun e => by subst i; exact ⟨rfl,yes.1,diff⟩⟩
      rw [stopped]
      simp only [use,only,consumed yes.2]
      simp
    refine ⟨fun h => (finalStop done).mp (precedes on h),fun h =>
      forkAtMost (fun dead => (dead _ on).elim) ?_⟩
    intro v stepTaken
    cases stepTaken with
    | planned first => simp [noAg] at first
    | returnOf debt can =>
      cases (mem _).mp debt |>.1
      exact (finalStop done).mpr h
  next no =>
    apply finalStop
    rw [stopped]
    refine ⟨noAg,?_⟩
    intro p debt on
    obtain ⟨rfl,ne,_⟩ := (mem _).mp debt
    exact no ⟨ne,on⟩

theorem bothOrders (on : enabled s x y) (live : enabled s a b) (P : Place G → Prop) :
    ensures (lastTwo s μ x y a b) P ↔
      P (firstInvite s μ x y a b) ∧ P (firstAgenda s μ x y a b) := by
  have both := offered (μ := μ) on [(a,b)] P
  dsimp only at both
  refine Iff.trans both ?_
  rw [← initiated on P,← afterPlan on live P]
  refine ⟨fun h => ⟨h.1,h.2 _ _ _ rfl⟩,fun h => ⟨h.1,?_⟩⟩
  intro i j L eq
  cases eq
  exact h.2

open AfterChoice

theorem pairOfEnds {t l r : Place G} (both : ∀ P, ensures t P ↔ P l ∧ P r)
    {A : Type*} (read : Place G → A) :
    finalAt (process t) read t ↔ read l = read r := by
  constructor
  · intro f
    obtain ⟨v,ok⟩ := inevitable (D := process t) termination t
    have constant : ensures t (fun w => read w = read v) := fun _ h => f _ _ h ok
    obtain ⟨a,b⟩ := (both _).mp constant
    exact a.trans b.symm
  intro eq
  have fixed : ensures t (fun w => read w = read r) :=
    (both _).mpr ⟨eq,rfl⟩
  exact fun _ _ a b => (fixed _ a).trans (fixed _ b).symm

theorem atTheFork (on : enabled s x y) (live : enabled s a b) (μ : Field G)
    {A : Type*} (read : Place G → A) :
    finalAt (process (lastTwo s μ x y a b)) read (lastTwo s μ x y a b) ↔
      read (firstInvite s μ x y a b) = read (firstAgenda s μ x y a b) :=
  pairOfEnds (bothOrders on live) read

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
