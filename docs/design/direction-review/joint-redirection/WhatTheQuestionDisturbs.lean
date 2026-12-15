import DifferentAtTheFirstCall
import KeepOrForget

/-! Take any collection of individually costly deliveries. Their
possible extra items commute with one another. The histories do
not have to be independent or exhaustive. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s t a b P R H : State G}
    {x y z w r : G} {p q : Plan G} {T : State G → Prop}

structure Alternatives (s H : State G) : Prop where
  apart : Disjoint s H
  parallel : ∀ x ∈ H, ∀ y ∈ H, x*y = y*x
  closes : ∀ z ∈ H, blockedBy s s z
  creates : ∀ z ∈ H, canMake s z

def between (s H t : State G) := s ⊆ t ∧ t ⊆ s ∪ H

theorem ofInquiries (comm : ∀ x ∈ H, ∀ y ∈ H, x*y = y*x)
    (how : ∀ x ∈ H, ∃ d : Scene s, costly d ∧ d.goal = x) : Alternatives s H := by
  refine ⟨disjoint_left.mpr ?_,comm,?_,?_⟩
  · intro x here m
    obtain ⟨d,_,rfl⟩ := how x m
    exact d.absent here
  · intro x m
    obtain ⟨d,cost,rfl⟩ := how x m
    exact ((lossExactly (Subset.refl _) d.absent d.attainable).mp cost).1
  intro x m
  obtain ⟨d,cost,rfl⟩ := how x m
  exact immediateOnly (Subset.refl _) d.absent d.attainable cost

theorem independent (m : Alternatives s H) (hz : z ∈ H) (a0 : between s H a)
    (b0 : between s H b) : alike z a b := by
  intro i live
  have outside : i ∉ H := fun h => live (m.parallel _ h _ hz)
  exact ⟨fun h => b0.1 ((mem_union.mp (a0.2 h)).resolve_right outside),
    fun h => a0.1 ((mem_union.mp (b0.2 h)).resolve_right outside)⟩

theorem exposes (m : Alternatives s H) (a0 : between s H a) (b0 : between s H b)
    (on : enabled a x y) (off : ¬enabled b x y) :
    ∃ w ∈ H, x*y ∈ actsWith s w ∧
      ∀ t, between s H t → (enabled t x y ↔ w ∈ t) := by
  obtain ⟨l,r,act⟩ := on
  rcases mem_union.mp (a0.2 l) with known|extra
  · have hy := (mem_union.mp (a0.2 r)).resolve_left fun h => off ⟨b0.1 known,b0.1 h,act⟩
    exact ⟨y,hy,mem_filter.mpr ⟨(m.closes _ hy _ known act).1,(stillActive act).1⟩,
      fun _ t => ⟨fun h => h.2.1,fun h => ⟨t.1 known,h,act⟩⟩⟩
  have known := (mem_union.mp (a0.2 r)).resolve_right fun h => act (m.parallel _ extra _ h)
  exact ⟨x,extra,mem_filter.mpr ⟨(m.closes _ extra _ known act.symm).2,
    (stillActive act.symm).2⟩,
    fun _ t => ⟨fun h => h.1,fun h => ⟨h,t.1 known,act⟩⟩⟩

def meets (P R t : State G) (z : G) (p : Plan G) :=
  fulfills P t z 2 p ∧ R ⊆ finish t 2 p

theorem mustPayHere (h : meets P R t z (.ask x y p q)) (hit : enabled t x y)
    (old : x*y ∈ t) (fresh : z ≠ x*y) :
    x*y ∉ P ∧ (z ∉ t → x*y ∉ R) := by
  have gone : x*y ∉ step t x y := by rw [step,if_pos hit,target];exact not_not.mpr old
  refine ⟨fun a => gone ((continueHere h.1).1 a),?_⟩
  intro absent want
  have need := (continueHere h.1).2.1
  rw [if_pos hit] at need
  have held := h.2 want
  rw [finish,path,run,if_pos hit] at held
  exact cannotFillTwo fresh (fun k => absent ((notChanged _ fresh).mp k)) gone need held

end JointDecision.Attempts.Futures.Handoff.Several
