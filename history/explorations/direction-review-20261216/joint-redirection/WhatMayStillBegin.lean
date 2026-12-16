import ConservedMenu
import FromTheSameFour

/-! Restoring X at once need not foreclose a later return. Two of the three ways to do so lose it for every continuation through existing invitations. The third leaves the opportunity open. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

namespace FromOneDeparture

/-- A name present and then lost in the earlier history. -/
def z := h*J
def once := sceneAfter (afterTwo false) [(W,D),(P,A),(T,J),(h,L),(h,L),(L,h),(h,J)]
def canReturn (s : Site) := ∃ l, Ties.Local s l ∧ z ∈ (sceneAfter s l).here
def byKNow := Ties.act cross (U,K)
def nextTwo : Script G := [(T,L),(D,C)]

theorem twiceGone :
    z ∈ once.here ∧ z ∉ (Ties.act once (h,J)).here ∧ z ∉ arrived.here ∧
    z ∉ cross.here ∧ z ∉ (nowHere true).here ∧ z ∉ (nowHere false).here ∧
    child (D,C) = z ∧ child (D,X) = C := by decide

theorem whenCFirst :
    Ready (nowHere true) (D,C) ∧ Visible (nowHere true) (D,C) ∧
    z ∈ (Ties.act (nowHere true) (D,C)).here := by decide

theorem keepWaiting :
    Ready cross (U,K) ∧ Visible cross (U,K) ∧
    byKNow.here = arrived.here ∧ byKNow.later = {(T,false,D)} ∧
    Ties.Local byKNow nextTwo ∧ VisiblePath byKNow nextTwo ∧
    (sceneAfter byKNow nextTwo).here = insert z (nowHere true).here := by
  simp only [nextTwo,Ties.Local,VisiblePath];decide

theorem noMore (s : Site) (a : NoFurtherOffers s)
    (out : z ∉ s.here ∪ s.calls.image child) : ¬canReturn s := by
  rintro ⟨l,r,b⟩
  exact out ((a.bound r).2.2 b)

theorem whenXFirst : ¬canReturn (nowHere false) :=
  noMore _ (by decide) (by decide)

theorem twoBlocks :
    (∀ f ∈ ({(L,T),(T,J)} : Finset (Call G)),
      let t := Ties.act cross f
      Ready cross f ∧ Visible cross f ∧ t.here = arrived.here ∧
      t.later = ∅ ∧ (D,X) ∈ t.calls ∧
      NoFurtherOffers t ∧ z ∉ t.here ∪ t.calls.image child) := by decide

theorem onlyThree :
    (options cross).filter (fun f => X ∈ (Ties.act cross f).here) =
      {(U,K),(L,T),(T,J)} := by decide

theorem exactlyOne (f : Call G) :
    (Ready cross f ∧ X ∈ (Ties.act cross f).here ∧ canReturn (Ties.act cross f)) ↔
    f = (U,K) := by
  constructor
  · rintro ⟨r,x,u⟩
    have m : f ∈ (options cross).filter (fun e => X ∈ (Ties.act cross e).here) :=
      mem_filter.mpr ⟨ready_iff.mp r,x⟩
    rw [onlyThree] at m
    rcases mem_insert.mp m with g|g
    · exact g
    obtain ⟨_,_,_,_,_,a,b⟩ := twoBlocks f g
    exact (noMore _ a b u).elim
  rintro rfl
  obtain ⟨r,_,v,_,w,_,eq⟩ := keepWaiting
  exact ⟨r,v.symm ▸ (by decide : X ∈ arrived.here),nextTwo,w,
    eq.symm ▸ mem_insert_self _ _⟩

end FromOneDeparture

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
