import TwoDeliveries
import TheTwoMeet

/-! Allow every later choice to depend on the full truth. A first
operation can still be forced: one of the two possible materials
has an extra item and must lose two items within two attempts. -/
set_option autoImplicit false
namespace JointDecision.Hidden.Delivery
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G]
  {s t l r : State G} {a b k x y : G}

def close (s t : State G) := ∃ L : Script G, L.length ≤ 1 ∧ run s L = t

/-- If a must be removed, even a replacement of b from some
other source cannot fit into the remaining single attempt. -/
theorem leaveAlone (can : close s t) (ne : a ≠ b) (here : a ∈ s) (gone : a ∉ t) :
    b ∈ s ↔ b ∈ t := by
  obtain ⟨L,short,rfl⟩ := can
  have need : a ∈ products L := by
    by_contra h
    exact gone ((unchangedElsewhere s h).mpr here)
  apply (unchangedElsewhere _ _).symm
  match L with
  | [] => simp [products]
  | [c] => simp [products] at need ⊢;exact need ▸ ne.symm
  | _::_::_ => simp at short

theorem mustTouch (can : close (step (insert k t) x y) l) (out : k ∉ t)
    (there : b ∈ t) (gone : b ∉ l) (no : k ∉ l) :
    enabled (insert k t) x y ∧ (x*y = k ∨ x*y = b) := by
  have different : k ≠ b := fun h => out (h.symm ▸ there)
  have forbid : k ∈ step (insert k t) x y → b ∈ step (insert k t) x y → False :=
    fun first second => gone ((leaveAlone can different first no).mp second)
  constructor
  · by_contra h
    rw [step,if_neg h] at forbid
    exact forbid (mem_insert_self ..) (mem_insert_of_mem there)
  by_contra! noHit
  exact forbid ((notChanged _ noHit.1.symm).mpr (mem_insert_self ..))
    ((notChanged _ noHit.2.symm).mpr (mem_insert_of_mem there))

/-- In the plain case a must go and b must stay. In the
augmented case b and k must go. No hypothesis on the second
operation beyond the one-call budget. -/
theorem mustSeparate (out : k ∉ t) (first : a ∈ t) (second : b ∈ t)
    (left : b ∉ l) (other : k ∉ l)
    (right : a ∉ r) (keep : b ∈ r) (fresh : k ∉ r)
    (marked : close (step (insert k t) x y) l) (plain : close (step t x y) r) :
    enabled (insert k t) x y ∧ ¬enabled t x y ∧ x*y = b := by
  obtain ⟨on,pick⟩ := mustTouch marked out second left other
  rcases pick with z|z
  · have back : step (insert k t) x y = t := by
      rw [step,if_pos on,z,Composite.flip,if_pos (mem_insert_self ..),erase_insert out]
    have forward := Composite.undo (insert k t) x y
    rw [back] at forward
    rw [forward] at plain
    have ne : a ≠ k := fun h => out (h ▸ first)
    exact (fresh ((leaveAlone plain ne (mem_insert_of_mem first) right).mp
      (mem_insert_self ..))).elim
  refine ⟨on,?_,z⟩
  intro also
  have ne : a ≠ b := fun e => right (e.symm ▸ keep)
  have still : a ∈ step t x y := (notChanged _ (z.symm ▸ ne)).mpr first
  have now := (leaveAlone plain ne still right).mpr keep
  rw [step,if_pos also,z,target] at now
  exact now second

end JointDecision.Hidden.Delivery

/-! Exclude the reverse factorization using only the actual stock.
If the requested result depends on the old arrival and the other
stock is also possible, the unique first attempt has to use K. -/
namespace JointDecision.Hidden.Delivery
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j : ℕ} {x y : G}

def canBegin (d : Two G) (P : Finset ℕ) (i j : ℕ) (c : Call G) :=
  close (step (insert (extra d i j) (both d P i j)) c.1 c.2) (leftWith d P i) ∧
  close (step (both d P i j) c.1 c.2) (leftWith d P j)

variable (fr : d.Free)
include fr

theorem noReverse (P : Finset ℕ) (i j : ℕ) :
    extra d i j * partner d j ∉ insert (extra d i j) (both d P i j) := by
  rw [symmetric]
  unfold both leftWith extra
  have base := (direction fr P (rfl : j + (i+2) = j + (i+2))).2.1
  intro h
  rcases mem_insert.mp h with h|h
  · apply base
    rw [h]
    exact mem_insert_self ..
  rcases mem_insert.mp h with h|h
  · apply base
    rw [h]
    exact mem_insert_of_mem (mem_insert_self ..)
  rcases mem_insert.mp h with h|h
  · have inv := (backward (d := d) (rfl : j + (i+2) = j + (i+2))).2
    have e := congrArg Inv.inv (h.symm.trans inv)
    rw [inv_inv,inv_eq_of_mul_eq_one_right (reflection d i)] at e
    exact notR fr i (i+2) e
  exact base (mem_insert_of_mem (mem_insert_of_mem h))

theorem forced (ne : i ≠ j) (works : canBegin d P i j (x,y)) :
    x = d.mark i ∧ y = extra d i j := by
  have out := notAmong fr P i j
  have inL := inBoth d P i j
  have inR : leftWith d P j ⊆ both d P i j := by rw [eitherOrder];exact inBoth ..
  obtain ⟨on,off,hit⟩ := mustSeparate out
    (inL (show partner d i ∈ leftWith d P i from mem_insert_self ..))
    (inR (show partner d j ∈ leftWith d P j from mem_insert_self ..))
    (missingPartner fr P ne) (fun k => out (inL k))
    (missingPartner fr P ne.symm) (mem_insert_self ..) (fun k => out (inR k))
    works.1 works.2
  dsimp only at on off hit
  rcases mem_insert.mp on.1 with e|inX
  · subst x
    have eq : extra d i j * partner d j = y := by
      rw [← hit,← mul_assoc,extra,reflection,one_mul]
    exact (noReverse fr P i j (eq.symm ▸ on.2.1)).elim
  have yK : y = extra d i j :=
    (mem_insert.mp on.2.1).resolve_right (fun inY => off ⟨inX,inY,on.2.2⟩)
  refine ⟨mul_right_cancel (b := y) ?_,yK⟩
  rw [hit,yK,symmetric d i j]
  exact (minusMark d j i).symm

theorem beginIff (ne : i ≠ j) (mi : i ∈ P) (mj : j ∈ P) (g : gap P i j) (c : Call G) :
    canBegin d P i j c ↔ c = (d.mark i,extra d i j) := by
  rcases c with ⟨x,y⟩
  refine ⟨fun yes => Prod.ext (forced fr ne yes).1 (forced fr ne yes).2,?_⟩
  intro h
  cases h
  obtain ⟨a,b⟩ := nowOpen fr mi ne
  obtain ⟨_,u,v,h⟩ := direct fr ne g false
  change step (leftWith d P j) u v = both d P i j at h
  change close (step _ (d.mark i) (extra d i j)) _ ∧ close (step _ (d.mark i) (extra d i j)) _
  rw [a,b]
  constructor
  · refine ⟨[(partner d i,d.mark j)],le_rfl,?_⟩
    rw [run,run,← fromOne fr mj i,Composite.undo]
  exact ⟨[(u,v)],le_rfl,by rw [run,run,← h,Composite.undo]⟩

end JointDecision.Hidden.Delivery
