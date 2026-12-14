import ReadingSize

/-!
# Eliminate goal predicates and readings from the size test

A witness w chooses an outcome still reachable after each prefix.
It is not a path or a policy. One entire series must be incompatible
with a given exclusion. Different exclusions can use different series.
-/
set_option autoImplicit false
namespace OutcomeSeries

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment CommonOrigin ReadingRoute
open SeparateEnds ReadingSize

universe u
variable {S : Type u} {D : System S} (s : Sequence D) {k : Nat}
  {ws : List (Nat → S)}

def Supports (ws : List (Nat → S)) :=
  (∀ w ∈ ws, ∀ i, D.Reach (s.atTime i) (w i)) ∧
    ∀ x, Union (visit s) x → ∃ w ∈ ws, ∀ i, ¬ D.Bounded x (w i)

def Apart (D : System S) (ws : List (Nat → S)) :=
  ∀ w ∈ ws, ∀ v ∈ ws, w ≠ v → ∀ i j, ¬ D.Bounded (w i) (v j)

def Bound (k : Nat) := ∃ ws : List (Nat → S), ws.length ≤ k ∧ Supports s ws

def Cone (D : System S) (w : Nat → S) (t : S) := ∃ i, D.Reach (w i) t

theorem realize (support : Supports s ws) : Justifies s (ws.map (Cone D)) := by
  constructor
  · intro p m
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp m
    exact ⟨fun _ _ r ⟨i,y⟩ => ⟨i,y.trans r⟩,
      fun i => ⟨w i,support.1 w h i,i,.refl _⟩⟩
  · intro x bad
    obtain ⟨w,h,no⟩ := support.2 x bad
    exact ⟨_,List.mem_map.mpr ⟨w,h,rfl⟩,fun ⟨t,u,i,v⟩ => no i ⟨t,u,v⟩⟩

theorem extract (ok : Goals s k) :
    ∃ ws : List (Nat → S), ws.length ≤ k ∧ Supports s ws ∧ Apart D ws := by
  classical
  obtain ⟨ps,len,h⟩ := ok
  obtain ⟨gs,l,g⟩ := trim s (ps := ps) h fun _ m => m
  obtain ⟨us,ll,sep,v⟩ := reduce s g
  let pick := fun p n => if m : p ∈ us then Classical.choose ((v.1 p m).2 n) else s.atTime n
  have good : ∀ p ∈ us, ∀ n, D.Reach (s.atTime n) (pick p n) ∧ p (pick p n) := by
    intro p m n
    unfold pick
    rw [dif_pos m]
    exact Classical.choose_spec ((v.1 p m).2 n)
  refine ⟨us.map pick,?_,⟨?_,?_⟩,?_⟩
  · rw [List.length_map]
    exact Nat.le_trans ll (Nat.le_trans l len)
  · intro w m i
    obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
    exact (good p k i).1
  · intro x bad
    obtain ⟨p,m,no⟩ := v.2 x bad
    exact ⟨_,List.mem_map.mpr ⟨p,m,rfl⟩,fun i ⟨t,u,r⟩ =>
      no ⟨t,u,(v.1 p m).1 r (good p m i).2⟩⟩
  · intro w mw z mz ne i j hit
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp mw
    obtain ⟨q,n,rfl⟩ := List.mem_map.mp mz
    obtain ⟨t,u,r⟩ := hit
    exact ne (congrArg pick (sep p m q n t
      ((v.1 p m).1 u (good p m i).2) ((v.1 q n).1 r (good q n j).2)))

theorem goalsIff (k : Nat) : Goals s k ↔ Bound s k := by
  constructor
  · intro ok
    obtain ⟨ws,len,h,_⟩ := extract s ok
    exact ⟨ws,len,h⟩
  · rintro ⟨ws,len,h⟩
    exact ⟨_,by rw [List.length_map]; exact len,sound s (realize s h)⟩

theorem readingIff (k : Nat) : Alphabet s (k+1) ↔ Bound s k :=
  (sizeIff s k).trans (goalsIff s k)

theorem separateIff (k : Nat) :
    Bound s k ↔ ∃ ws : List (Nat → S), ws.length ≤ k ∧ Supports s ws ∧ Apart D ws :=
  ⟨fun h => extract s ((goalsIff s k).mpr h),fun ⟨ws,l,h,_⟩ => ⟨ws,l,h⟩⟩

#print axioms realize
#print axioms extract
#print axioms goalsIff
#print axioms readingIff
#print axioms separateIff

end OutcomeSeries
