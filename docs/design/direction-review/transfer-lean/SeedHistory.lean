import ScheduleChoice
import SmallCover

/-!
# Exact depth requirements read off from a choice history

On single constituents the least set of offers missing a separating
goal at y is the actual transitive cone of y. This is valid for arbitrary
histories, with no finiteness assumption on the options or menus.
-/
set_option autoImplicit false
namespace SeedHistory

open Intrinsic.Formation DisjointAssembly DisjointContext ChoiceTests ScheduleChoice
open SmallCover (Small restrictTo thin smallList)
universe u
variable {X : Type u}
variable {α : Type} {k : Nat} {U : α → Prop} {x y : α}
  {ns ms : List Nat} {H : Concern.History α}

theorem seedIff : Strikes seed U x k ↔ ¬ U x ∧ Small k U := by
  constructor
  · rintro ⟨_,xs,_,le,d,m⟩
    have incl : ∀ a, U a → a ∈ xs := by
      intro a ua
      obtain ⟨b,h,p⟩ := m a ua (stock_live (atZero a))
      rw [source,List.mem_singleton] at p
      exact p ▸ h
    exact ⟨fun ux => d x (incl x ux) (.head _),xs,le,incl⟩
  · rintro ⟨out,xs,len,cover⟩
    obtain ⟨ys,nd,small,eq⟩ := thin cover
    refine ⟨stock_live (atZero _),ys,nd,Nat.le_trans small len,?_,
      fun a u _ => ⟨a,(eq _).mpr u,.head _⟩⟩
    intro a m h
    rw [source,List.mem_singleton] at h
    exact out (h ▸ (eq _).mp m)

def cone (H : Concern.History X) (y : X) := Concern.Path id H y

theorem least {U : X → Prop} {y : X} {H : Concern.History X}
    (incl : U y) (closed : Down H U) : ∀ a, cone H y a → U a := by
  intro a h
  induction h with
  | here => exact incl
  | step _ ho pu mv ih =>
    exact closed.2 _ _ ⟨⟨_,ho⟩,pu,mv⟩ ih

theorem down {H : Concern.History X} {y x : X} (n : no H y x) :
    Down H (cone H y) := by
  obtain ⟨i,ry,_⟩ := n
  constructor
  · intro a h
    cases h with
    | here => exact ⟨i,i.val.rejectOffered ry⟩
    | step _ ho _ mv => exact ⟨⟨_,ho⟩,mv⟩
  · rintro a b ⟨j,p,m⟩ h
    exact .step h j.property p m

/-- Two independent obstructions. A path back to the pick contradicts
even an unconstrained order. A large cone obstructs this schedule. -/
theorem exactIff :
    Accounts (can ns seed) H ↔
      ∀ y x, no H y x → ¬ cone H y x ∧ Small (capacity ns) (cone H y) := by
  rw [accountsIff]
  constructor
  · intro hs y x n
    obtain ⟨U,m,out,closed,ok⟩ := hs y x n
    obtain ⟨i,_,p⟩ := n
    have sub := least m closed
    exact ⟨fun h => out (sub _ h),
      restrictTo (seedIff.mp (ok x ⟨i,p⟩ out)).2 sub⟩
  · intro h y x n
    obtain ⟨free,size⟩ := h y x n
    exact ⟨cone H y,.here _,free,down n,fun _ _ a => seedIff.mpr ⟨a,size⟩⟩

theorem orderIff :
    Accounts (can ns seed) H ↔ Concern.Fits id H ∧
      ∀ y x, no H y x → Small (capacity ns) (cone H y) := by
  rw [exactIff,Concern.fits_iff]
  constructor
  · intro h
    refine ⟨?_,fun _ _ n => (h _ _ n).2⟩
    rintro ⟨o,ho,x,y,p,r,path⟩
    exact (h y x ⟨⟨o,ho⟩,r,p⟩).1 path
  · rintro ⟨ok,small⟩ y x n
    refine ⟨?_,small y x n⟩
    obtain ⟨i,r,p⟩ := n
    exact fun h => ok ⟨_,i.property,x,y,p,r,h⟩

theorem group {y : α} (hy : U y) :
    Accounts (can ns seed) (two U hy x) ↔ ¬ U x ∧ Small (capacity ns) U :=
  (replay hy).trans seedIff

theorem separate (pos : 0 < capacity ns) (x y : α) :
    Apart (can ns seed) x y ↔ x ≠ y := by
  constructor
  · rintro ⟨_,v,m⟩ rfl
    exact m v
  · intro ne
    have h : Strikes seed (fun a => a = y) x (capacity ns) :=
      seedIff.mpr ⟨ne,[y],pos,by rintro _ rfl; exact .head _⟩
    obtain ⟨c,cx,none⟩ := uncovered.mp (strikesIff.mpr h)
    exact ⟨c,cx,none y rfl⟩

theorem single (pos : 0 < capacity ns) (o : Concern.Record α) :
    Accounts (can ns seed) (only o) ↔ ∀ x, o.picked x → ¬ o.rejected x := by
  rw [one]
  exact ⟨fun h a p r => (separate pos a a).mp (h a p a r) rfl,
    fun h a p b r => (separate pos a b).mpr fun eq => h a p (eq.symm ▸ r)⟩

#print axioms seedIff
#print axioms least
#print axioms down
#print axioms exactIff
#print axioms orderIff
#print axioms group
#print axioms separate
#print axioms single

end SeedHistory
