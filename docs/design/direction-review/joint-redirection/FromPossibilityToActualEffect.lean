import AnInvitationAndItsLastChance

/-! When does a particular unfulfilled invitation ever make a difference? The shortest preparation under free scheduling is also the shortest separating external agenda. Holds for any group and any initial eight-state records. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open Intrinsic AfterChoice Composite.Possibility.Loss JointDecision.Residue

variable {μ : Field G}

def affects (s : State G) (μ : Field G) (x y : G) (n : ℕ) :=
  ∃ L : Script G, L.length ≤ n ∧
    ∀ r q, finishes ⟨s,μ,{(x,y)},L⟩ r → finishes ⟨s,μ,∅,L⟩ q → r.stock ≠ q.stock

theorem bothCanFinish {l r : Place G} {e : Call G} (h : hidden e l r) :
    ∃ v w, finishes l v ∧ finishes r w ∧ v.stock = w.stock := by
  obtain ⟨v,past,done⟩ := inevitable (D := process l) termination l
  obtain ⟨w,way,same⟩ := AfterChoice.follow (D := process l) (cannotSeparate e) h past
  refine ⟨v,w,⟨past,done⟩,⟨apartRoot l r way,?_⟩,
    congrArg Prod.fst same.2.2⟩
  intro z next
  obtain ⟨_,step,_⟩ := cannotSeparate e ⟨same.2.1,same.1,same.2.2.symm⟩ next
  exact done _ step

theorem mustBeInTime (diff : affects s μ x y n) : byThen s x y n := by
  obtain ⟨L,time,apart⟩ := diff
  by_contra no
  have late : ¬byThen s x y L.length := by
    rintro ⟨K,ok,can⟩
    exact no ⟨K,ok.trans time,can⟩
  have same : hidden (x,y) ⟨s,μ,{(x,y)},L⟩ ⟨s,μ,∅,L⟩ := by
    simp [hidden,lookingWithout,unavailable,opportunities,late]
  obtain ⟨r,q,p,a,e⟩ := bothCanFinish same
  exact apart r q p a e

theorem rightNow (on : enabled s x y) (μ : Field G) :
    affects s μ x y 0 := by
  refine ⟨[],le_rfl,?_⟩
  let t : Place G := ⟨s,μ,{(x,y)},[]⟩
  let r : Place G := ⟨s,μ,∅,[]⟩
  have atT : ensures t (fun w => w.stock = step s x y) := by
    rw [onlyReturn (t := t) (x := x) (y := y) rfl (mem_singleton_self _) on
      (fun _ h _ => mem_singleton.mp h)]
    rw [finalStop (by rw [stopped]; simp [use,t,consumed on])]
    rfl
  have atR : ensures r (fun w => w.stock = s) :=
    (finalStop (by rw [stopped];simp [r])).mpr rfl
  intro l q a b
  rw [atT _ a,atR _ b]
  exact ((forced on).mp rfl).1

theorem prepareByAdding (right : y ∈ s) (new : adding s L)
    (ready : enabled (run s L) x y) (μ : Field G) : affects s μ x y L.length := by
  induction L generalizing s μ with
  | nil => exact rightNow ready μ
  | cons p L ih =>
    by_cases now : enabled s x y
    · obtain ⟨K,small,both⟩ := rightNow now μ
      exact ⟨K,small.trans (Nat.zero_le _),both⟩
    obtain ⟨a,b⟩ := p
    obtain ⟨on,absent,tail⟩ := new
    have stock := inserted on absent
    rw [run] at ready
    rw [← stock] at tail
    have kept : y ∈ step s a b := by rw [stock];exact mem_insert_of_mem right
    obtain ⟨K,len,both⟩ := ih kept tail ready (tick s μ a b)
    refine ⟨(a,b)::K,Nat.succ_le_succ len,?_⟩
    have pending : update s {(x,y)} a b = {(x,y)} := by
      have ne : (x,y) ≠ (a,b) := by rintro e;cases e; exact now on
      have out : y ≠ a*b := fun e => absent (e ▸ right)
      ext i
      by_cases eq : i = (x,y)
      · subst i
        simp [update,on,ne,out]
      simp [update,on,eq]
    have left (P : Place G → Prop) :
        ensures ⟨s,μ,{(x,y)},(a,b)::K⟩ P ↔
        ensures ⟨step s a b,tick s μ a b,{(x,y)},K⟩ P := by
      rw [sole rfl (by intro p h; obtain rfl := mem_singleton.mp h; exact now),use,pending]
    have other (P : Place G → Prop) :
        ensures ⟨s,μ,∅,(a,b)::K⟩ P ↔
        ensures ⟨step s a b,tick s μ a b,∅,K⟩ P := by
      rw [sole rfl (by simp),use,emptyAgain (fun _ => on)]
    intro r q first second
    exact (left _).mpr (fun t ht => (other _).mpr (fun w hw => both t w ht hw)) r first q second

theorem whenItCanMatter (right : y ∈ s) (μ : Field G) (n : ℕ) :
    affects s μ x y n ↔ byThen s x y n := by
  refine ⟨mustBeInTime,?_⟩
  rintro ⟨L,time,on⟩
  obtain ⟨M,add,small,eq⟩ := harvest (Subset.refl s) L
  have here : run s L ⊆ run s M := by rw [eq]; exact (endSub ..).trans subset_union_right
  obtain ⟨K,le,diff⟩ := prepareByAdding right add (enabledMore here on) μ
  exact ⟨K,le.trans (small.trans time),diff⟩

theorem eventually (right : y ∈ s) (μ : Field G) :
    (∃ n, affects s μ x y n) ↔ May s x y := by
  constructor
  · rintro ⟨n,w⟩
    obtain ⟨L,_,on⟩ := mustBeInTime w
    have ever (s : State G) (L : Script G) : reaches s (run s L) := by
      induction L generalizing s with
      | nil => exact Residue.same _
      | cons p L ih =>
        obtain ⟨i,j⟩ := p
        exact (withinReach s i j).trans (ih _)
    exact ⟨_,ever s L,on⟩
  rintro ⟨_,⟨L,_,rfl⟩,on⟩
  exact ⟨_,(whenItCanMatter right μ L.length).mpr ⟨L,le_rfl,on⟩⟩

theorem whatHasToBeBorn (right : y ∈ s) (μ : Field G) :
    (∃ n, affects s μ x y n) ↔ generated s x ∧ x*y ≠ y*x := by
  rw [eventually right,may_iff,and_iff_right (seed right)]

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
