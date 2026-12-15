import LastReports
import HeardCalls

/-! All three replies from delivery can still fail to distinguish
earlier origins. Compute the record with the earlier reader
and the very same plans that made the deliveries. -/
set_option autoImplicit false
namespace JointDecision.Hidden.Delivery
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j : ℕ}

variable (fr : d.Free) (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) (g : gap P i j)
include fr mi mj ne g

theorem receipts :
    heard (leftWith d P i) 3 (fixed (shortList d i j)) = [true,false,true] ∧
    heard (leftWith d P j) 3 (fixed (shortList d i j)) = [false,true,false] := by
  let s := leftWith d P i
  let t := leftWith d P j
  let k := extra d i j
  let c := across d j i
  have first : enabled s (partner d i) (d.mark j) :=
    ⟨mem_insert_self ..,mem_insert_of_mem (availableMark fr mj),clashMark fr _ _⟩
  have absent : ¬enabled t (partner d i) (d.mark j) :=
    fun e => missingPartner fr P ne.symm e.1
  have out : partner d j ∉ insert k s := by
    have neq : partner d j ≠ k := fun e =>
      notAmong fr P i j (show k ∈ both d P i j from e ▸ mem_insert_self ..)
    simp [neq,s,missingPartner fr P ne]
  have inert : ¬enabled (insert k s) c.1 c.2 := by
    intro h
    unfold c across at h
    split at h
    · exact out h.1
    exact out h.2.1
  have stays : step (insert k s) c.1 c.2 = insert k s := if_neg inert
  have make : enabled t c.1 c.2 := (makeOther fr ne.symm g.symm).1
  have adds : step t c.1 c.2 = both d P i j :=
    (makeOther fr ne.symm g.symm).2.2.trans (eitherOrder ..)
  have last : enabled (insert k s) (d.mark i) k :=
    ⟨mem_insert_of_mem (mem_insert_of_mem (availableMark fr mi)),
      mem_insert_self ..,(clashMark fr _ _).symm⟩
  have silent : ¬enabled (both d P i j) (d.mark i) k :=
    fun h => notAmong fr P i j h.2.1
  have one : step s (partner d i) (d.mark j) = insert k s := fromOne fr mj i
  have two : step t (partner d i) (d.mark j) = t := fromOther fr P ne
  let list := [(partner d i,d.mark j),(c.1,c.2),(d.mark i,k)]
  change heard s 3 (fixed list) = _ ∧ heard t 3 (fixed list) = _
  simp only [list,fixed,heard,ite_self,one,two,adds,stays,decide_eq_true first,
    decide_eq_false absent,decide_eq_false inert,decide_eq_true make,
    decide_eq_true last,decide_eq_false silent,and_self]

end JointDecision.Hidden.Delivery
