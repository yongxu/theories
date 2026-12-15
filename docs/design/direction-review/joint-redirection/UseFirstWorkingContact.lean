import TheThreeContacts

/-! A single list suffices. On a miss try the next pair. On a hit keep exactly the requested product and undo every other change. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.TwoWorlds
open Several Roles
variable {a b c d : G} {r u v : Plan G} {T : State G → Prop}

def once (x y : G) : Plan G := .ask x y .stop .stop
def applyList (z x y a b c d : G) : Plan G :=
  .ask x y (once x y)
    (.ask a b (if a*b = z then .stop else once a b) (once c d))

theorem takingAnother (miss : ¬enabled s x y)
    (ok : endsAt s s t n q) : endsAt s s t (n+1) (.ask x y p q) := by
  rw [endsAt,finish,path,if_neg miss,keptDuring,run,show step s x y = s from if_neg miss]
  exact ⟨⟨Subset.refl _,ok.1⟩,ok.2⟩

theorem succeeds (out : z ∉ s) (make : makeOne s z a b c d) :
    endsAt s s (insert z s) 2 (.ask a b (if a*b = z then .stop else once a b) (once c d)) := by
  rcases make with ⟨on,prod⟩ | ⟨off,on,prod⟩
  · rw [if_pos prod,endsAt,finish,path,if_pos on,path,keptDuring,keptDuring,run,run,
      (exchanges out on prod).1]
    exact ⟨⟨Subset.refl _,subset_insert ..⟩,rfl⟩
  apply takingAnother off
  rw [once,endsAt,finish,path,path,keptDuring,keptDuring,run,run,(exchanges out on prod).1]
  exact ⟨⟨Subset.refl _,subset_insert ..⟩,rfl⟩

theorem restoresAtTwo (on : enabled s x y) (safe : x*y ∉ s) :
    endsAt s s s 2 (.ask x y (once x y) q) := by
  rw [endsAt,finish,path,if_pos on,once,path,path,keptDuring,keptDuring,keptDuring,
    run,run,run,Composite.undo,inserted on safe]
  exact ⟨⟨Subset.refl _,subset_insert ..,Subset.refl _⟩,rfl⟩

theorem productApart (off : ¬enabled s a b) (on : enabled (insert z s) a b) :
    a*b ≠ z := by
  intro eq
  exact off ⟨(mem_insert.mp on.1).resolve_left ((different on.2.2).1.trans_eq eq),
      (mem_insert.mp on.2.1).resolve_left ((different on.2.2).2.trans_eq eq),on.2.2⟩

theorem sufficient (out : z ∉ s) (ok : listWorks s z x y a b c d) :
    exactBoth s z 3 (applyList z x y a b c d) := by
  obtain ⟨miss,make,hi⟩ := ok
  refine ⟨takingAnother miss (succeeds out make),?_⟩
  rcases hi with ⟨hit,safe⟩|⟨off,low,hit,safe⟩
  · have fresh : x*y ∉ insert z s := fun h =>
      safe ((mem_insert.mp h).resolve_left (productApart miss hit))
    rw [applyList,endsAt,finish,path,if_pos hit,once,path,ite_self,path,keptDuring,
      keptDuring,keptDuring,run,run,run,Composite.undo,inserted hit fresh]
    exact ⟨⟨Subset.refl _,subset_insert ..,Subset.refl _⟩,rfl⟩
  have new := productApart low hit
  have fresh : a*b ∉ insert z s := fun h => safe ((mem_insert.mp h).resolve_left new)
  unfold applyList
  rw [if_neg new]
  exact takingAnother off (restoresAtTwo hit fresh)

theorem threeIff (out : ∀ s, T s → z ∉ s) :
    (∃ p, ∀ s, T s → exactBoth s z 3 p) ↔
    ∃ x y a b c d, ∀ s, T s → listWorks s z x y a b c d := by
  constructor
  · rintro ⟨p,ok⟩
    exact ⟨_,_,_,_,_,_,fun s hs => required (out s hs) (ok s hs)⟩
  rintro ⟨x,y,a,b,c,d,ok⟩
  exact ⟨_,fun s hs => sufficient (out s hs) (ok s hs)⟩

end Handoff.TwoWorlds

end JointDecision.Attempts.Futures
