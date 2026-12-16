import WaitingThroughTheRest

/-! The final ordinary attempt may itself fail while the earlier invitation waits. Its own invitation can awaken at the newly made product. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

variable {μ : Field G} {a b : G}

/-- There is an offer and exactly one usable one. -/
theorem onlyReturn {t : Place G} (no : t.agenda = []) (yes : (x,y) ∈ t.records)
    (on : enabled t.stock x y)
    (all : ∀ p ∈ t.records, enabled t.stock p.1 p.2 → p = (x,y))
    (P : Place G → Prop) : ensures t P ↔ ensures (use t x y []) P := by
  have useIt : Next t (use t x y []) := no ▸ Next.returnOf yes on
  refine ⟨precedes useIt,fun done => forkAtMost (fun h => (h _ useIt).elim) ?_⟩
  intro u via
  cases via with
  | planned head => simp [no] at head
  | returnOf pending can =>
    cases all _ pending can
    rw [no]
    exact done

theorem lastReturn {t : Place G} (no : t.agenda = [])
    (all : ∀ p ∈ t.records, p = (a,b)) (P : Place G → Prop) :
    ensures t P ↔ P (if (a,b) ∈ t.records ∧ enabled t.stock a b then use t a b [] else t) := by
  split
  next useIt =>
    rw [onlyReturn no useIt.1 useIt.2 (fun p h _ => all p h)]
    apply finalStop
    have one : t.records = {(a,b)} := by
      ext p
      rw [mem_singleton]
      exact ⟨all _,fun e => e ▸ useIt.1⟩
    rw [stopped]
    simp [use,one,consumed useIt.2]
  next cannot =>
    apply finalStop
    rw [stopped]
    refine ⟨no,?_⟩
    intro p debt can
    obtain rfl := all p debt
    exact cannot ⟨debt,can⟩

def awakened (s : State G) (μ : Field G) (x y a b : G) :=
  let t := planFirst s μ x y a b
  if b = y then t else
    let w := use t x y []
    if b ∈ s ∧ enabled (step s x y) a b then use w a b [] else w

theorem afterMiss (on : enabled s x y) (off : ¬enabled s a b) (P : Place G → Prop) :
    ensures (planFirst s μ x y a b) P ↔ P (awakened s μ x y a b) := by
  let t := planFirst s μ x y a b
  have no : t.agenda = [] := rfl
  have state : t.stock = s := if_neg off
  have debt (p : Call G) : p ∈ t.records ↔
      (p = (a,b) ∧ b ∈ s) ∨ (p = (x,y) ∧ b ≠ y) := by
    by_cases here : b ∈ s
    · by_cases eq : p = (x,y)
      · subst p; simp [t,planFirst,lastTwo,use,update,off,here,ne_comm]
      simp [t,planFirst,lastTwo,use,update,off,here,eq]
    have diff : b ≠ y := fun h => here (h ▸ on.2.1)
    simp [t,planFirst,lastTwo,use,update,off,here,diff]
  unfold awakened
  dsimp only
  change ensures t P ↔ _
  by_cases same : b = y
  · rw [if_pos same]
    apply finalStop
    rw [stopped]
    refine ⟨no,?_⟩
    intro p pending
    obtain rfl := ((debt _).mp pending).elim And.left fun h => (h.2 same).elim
    rwa [state]
  rw [if_neg same]
  have active : enabled t.stock x y := by rwa [state]
  have first : (x,y) ∈ t.records := (debt _).mpr (.inr ⟨rfl,same⟩)
  have uniq : ∀ p ∈ t.records, enabled t.stock p.1 p.2 → p = (x,y) := by
    intro p owe act
    rw [state] at act
    rcases (debt _).mp owe with ⟨rfl,_⟩ | h
    · exact (off act).elim
    exact h.1
  let w := use t x y []
  have rest (p : Call G) :
      p ∈ w.records ↔ p = (a,b) ∧ b ∈ s ∧ b ≠ x*y := by
    have ne : (a,b) ≠ (x,y) := fun eq => same (Prod.mk.inj eq).2
    simp only [w,use,update,if_pos active,mem_filter,mem_erase,debt]
    constructor
    · rintro ⟨⟨d,⟨rfl,here⟩|⟨rfl,_⟩⟩,out⟩
      · exact ⟨rfl,here,out⟩
      exact (d rfl).elim
    rintro ⟨rfl,here,out⟩
    exact ⟨⟨ne,.inl ⟨rfl,here⟩⟩,out⟩
  have condition : (a,b) ∈ w.records ∧ enabled w.stock a b ↔
      b ∈ s ∧ enabled (step s x y) a b := by
    have stock : w.stock = step s x y := by simp only [w,use,state]
    rw [stock,rest]
    refine ⟨fun h => ⟨h.1.2.1,h.2⟩,fun h => ⟨⟨rfl,h.1,?_⟩,h.2⟩⟩
    intro eq
    have present := h.2.2.1
    rw [step,if_pos on,eq,target] at present
    exact present (eq ▸ h.1)
  rw [onlyReturn no first active uniq]
  have after := lastReturn (t := w) rfl (fun p h => ((rest p).mp h).1) P
  rw [if_congr condition rfl rfl] at after
  exact after

theorem missOrders (on : enabled s x y) (off : ¬enabled s a b) (P : Place G → Prop) :
    ensures (lastTwo s μ x y a b) P ↔
      P (firstInvite s μ x y a b) ∧ P (awakened s μ x y a b) := by
  have both := offered (μ := μ) on [(a,b)] P
  dsimp only at both
  refine Iff.trans both ?_
  rw [← initiated on P,← afterMiss on off P]
  refine ⟨fun h => ⟨h.1,h.2 _ _ _ rfl⟩,fun h => ⟨h.1,?_⟩⟩
  intro i j L eq
  cases eq
  exact h.2

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
