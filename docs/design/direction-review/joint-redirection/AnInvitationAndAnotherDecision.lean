import WheneverAPartnerComesBack

/-! One genuine retry and one newly scheduled decision become physically indistinguishable at the very same contact. Their order can decide what the terminal stock will be. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open AfterChoice Intrinsic

variable {μ : Field G}

def crossing (s : State G) (μ : Field G) (x y : G) : Place G :=
  ⟨s,μ,{(x,y)},[(x,y)]⟩

def one (s : State G) (μ : Field G) (x y : G) : Place G :=
  ⟨step s x y,tick s μ x y,∅,[]⟩

def two (s : State G) (μ : Field G) (x y : G) : Place G :=
  ⟨s,tick (step s x y) (tick s μ x y) x y,∅,[]⟩

/-- The two immediate successors differ only in the unannounced agenda. -/
theorem samePresent (on : enabled s x y) (μ : Field G) :
    Next (crossing s μ x y) (one s μ x y) ∧
    Next (crossing s μ x y) {one s μ x y with agenda := [(x,y)]} := by
  have a : Next (crossing s μ x y) (use (crossing s μ x y) x y []) := .planned rfl
  have b : Next (crossing s μ x y) (use (crossing s μ x y) x y [(x,y)]) :=
    .returnOf (mem_singleton_self _) on
  simp only [use,crossing,consumed on] at a b
  exact ⟨a,b⟩

theorem oneMore (on : enabled s x y) {μ : Field G} (P : Place G → Prop) :
    ensures {one s μ x y with agenda := [(x,y)]} P ↔ P (two s μ x y) := by
  have later : Live (step s x y) [(x,y)] := ⟨Composite.stay on,trivial⟩
  have yes := noOthers (μ := tick s μ x y) (ofLive later) P
  rw [run,run,Composite.undo] at yes
  exact yes

theorem exactOutcomes (on : enabled s x y) {μ : Field G} (P : Place G → Prop) :
    ensures (crossing s μ x y) P ↔ P (one s μ x y) ∧ P (two s μ x y) := by
  have off : closed (one s μ x y) := by rw [stopped];simp [one]
  obtain ⟨a,b⟩ := samePresent on μ
  constructor
  · intro yes
    exact ⟨(finalStop off).mp (precedes a yes),(oneMore on _).mp (precedes b yes)⟩
  rintro ⟨p,q⟩
  refine forkAtMost (fun dead => (dead _ a).elim) ?_
  intro v h
  cases h with
  | @planned i j l first =>
    change [(x,y)] = (i,j)::l at first
    cases first
    simp only [use,crossing,consumed on]
    exact (finalStop off).mpr p
  | @returnOf i j pending can =>
    have e : (i,j) = (x,y) := mem_singleton.mp pending
    cases e
    simp only [use,crossing,consumed on]
    exact (oneMore on _).mpr q

/-- Exactly which readings are insensitive to this order? -/
theorem sameAnswer (on : enabled s x y) (μ : Field G) {A : Type*} (read : Place G → A) :
    let t := crossing s μ x y
    finalAt (process t) read t ↔ read (one s μ x y) = read (two s μ x y) := by
  intro t
  constructor
  · intro f
    obtain ⟨v,ok⟩ := inevitable (D := process t) termination t
    have constant : ensures t (fun w => read w = read v) := fun _ h => f _ _ h ok
    obtain ⟨a,b⟩ := (exactOutcomes on _).mp constant
    exact a.trans b.symm
  intro eq
  have fixed : ensures t (fun w => read w = read (two s μ x y)) :=
    (exactOutcomes on _).mpr ⟨eq,rfl⟩
  exact fun _ _ a b => (fixed _ a).trans (fixed _ b).symm

theorem differentStocks (on : enabled s x y) (μ : Field G) :
    let t := crossing s μ x y
    ¬finalAt (process t) Place.stock t := by
  intro t same
  exact ((Composite.forced on).mp rfl).1 ((sameAnswer on μ _).mp same)

/-- The two meetings change the material in opposite directions,
yet the first one writes everything the second would write. -/
theorem sameAllRecords (on : enabled s x y) (silent : (μ x).sent = false) :
    (one s μ x y).marks = (two s μ x y).marks := by
  change tick s μ x y = tick (step s x y) (tick s μ x y) x y
  rw [tick,if_pos on,tick,if_pos (Composite.stay on)]
  funext a
  by_cases i : a = x
  · subst a
    rw [sendSide,sendSide,sendSide]
    rfl
  by_cases j : a = y
  · subst a
    rw [getSide μ on.2.2,getSide _ on.2.2,sendSide,getSide μ on.2.2]
    have stopped : (takeIn (μ x).sent (μ y)).level = 3 := by
      rw [silent];rfl
    exact (shut _ stopped _).symm
  by_cases k : a = x*y
  · subst a
    rw [clearProduct μ on.2.2,clearProduct _ on.2.2]
  exact (untouched _ _ i j k).symm

theorem oneDecision (on : enabled s x y) (silent : (μ x).sent = false) :
    let t := crossing s μ x y
    finalAt (process t) Place.marks t ∧ ¬finalAt (process t) Place.stock t :=
  ⟨(sameAnswer on μ Place.marks).mpr (sameAllRecords on silent),differentStocks on μ⟩

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
