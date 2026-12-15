import UseTheReply

/-! No reading of the delivery is supplied. A plan can instead
use the response to a real attempt. If the original difference of
exponents remains available, any two desired endpoints (equal or
different) can be selected in two calls. -/
set_option autoImplicit false
namespace JointDecision.Hidden.Delivery
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j n : ℕ}

def want (d : Two G) (P : Finset ℕ) (i j : ℕ) (r : Bool) :=
  if r then leftWith d P i else leftWith d P j

def givenStock (d : Two G) (P : Finset ℕ) (i j : ℕ) (k : Bool) :=
  let t := both d P i j
  if k then insert (extra d i j) t else t

def cost (k : Bool) : ℕ := if k then 2 else 1

variable (fr : d.Free) (ne : i ≠ j)
include fr ne

theorem distinctResults : Function.Injective (want d P i j) := by
  intro x y e
  cases x <;> cases y
  · rfl
  · exact (twoOrigins fr P ne e.symm).elim
  · exact (twoOrigins fr P ne e).elim
  rfl

theorem necessary (k r : Bool) {tree : Plan G}
    (ok : finish (givenStock d P i j k) n tree = want d P i j r) : cost k ≤ n := by
  let t := both d P i j
  let u := insert (extra d i j) t
  let z := want d P i j r
  have available : ∃ b, b ∈ t ∧ b ∉ z := by
    cases r
    · exact ⟨_,inBoth d P i j (mem_insert_self ..),missingPartner fr P ne.symm⟩
    exact ⟨_,mem_insert_self ..,missingPartner fr P ne⟩
  obtain ⟨b,here,missing⟩ := available
  cases k
  · cases n
    · exact (missing ((show t = z from ok) ▸ here)).elim
    exact Nat.succ_le_succ (Nat.zero_le _)
  have diff : extra d i j ≠ b := fun e => notAmong fr P i j (e.symm ▸ here)
  have sub : z ⊆ t := by
    cases r
    · unfold t;rw [eitherOrder];exact inBoth ..
    exact inBoth ..
  have out : extra d i j ∉ z := fun h => notAmong fr P i j (sub h)
  exact (eachNeedsACall diff (s := u) (mem_insert_self ..) (mem_insert_of_mem here)
    out missing (L := path u n tree) ok).trans (size ..)

variable (g : gap P i j)
include g

theorem direct (r : Bool) :
    let z := want d P i j r
    z ⊆ both d P i j ∧ ∃ x y, step z x y = both d P i j := by
  cases r
  · rw [eitherOrder]
    exact ⟨inBoth ..,_,_,(makeOther fr ne.symm g.symm).2.2⟩
  exact ⟨inBoth ..,_,_,(makeOther fr ne g).2.2⟩

theorem plain (r : Bool) (m : ℕ) :
    ∃ tree, leavesOnly d.a (both d P i j) (want d P i j r) (m+1) tree := by
  obtain ⟨sub,x,y,h⟩ := direct fr ne g r
  have back := (congrArg (fun s => step s x y) h.symm).trans (Composite.undo ..)
  have safe : d.a ∉ want d P i j r := fun a => stillAbsent fr P i j (sub a)
  refine ⟨fixed [(x,y)],?_⟩
  rw [leavesOnly,finish,fixedPath _ _ _ (by simp),run,run,retains,retains]
  change step (both d P i j) x y = _ at back
  rw [back]
  exact ⟨rfl,⟨sub,stillAbsent fr _ _ _⟩,Subset.refl _,safe⟩

theorem anyPair (mi : i ∈ P) (mj : j ∈ P) (marked unmarked : Bool) (m : ℕ) :
    ∃ tree, ∀ k, leavesOnly d.a (givenStock d P i j k)
      (want d P i j (if k then marked else unmarked)) (m+2) tree := by
  obtain ⟨sub,x,y,h⟩ := direct fr ne g unmarked
  cases marked
  · rw [eitherOrder] at sub h
    obtain ⟨tree,l,r⟩ := twoOffers fr mj mi ne.symm h sub m
    rw [symmetric d j i,eitherOrder d P j i] at l
    rw [eitherOrder d P j i] at r
    exact ⟨tree,by rintro (_|_);exact r;exact l⟩
  obtain ⟨tree,l,r⟩ := twoOffers fr mi mj ne h sub m
  exact ⟨tree,by rintro (_|_);exact r;exact l⟩

end JointDecision.Hidden.Delivery
