import TwoWholeFamilies

/-! Generalize the single extra on each side to any finite
collection. It is sufficient to be able to replace each difference
with one call that misses on the other side. New opportunities
can now appear sooner than ANY path from the common part. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t u goal : State G}
    {n : ℕ} {L : Script G} {z : G}

/-- The very same call must leave the delivery with z alone. -/
def fills (s t u : State G) :=
  ∀ z ∈ t, z ∉ s → ∃ x y, ¬enabled t x y ∧ enabled u x y ∧ x*y = z

theorem avoidMany (left : s ⊆ t) (good : adding s L) (skip : t ∩ run s L ⊆ s) :
    run s L ⊆ run t L := by
  induction L generalizing s t with
  | nil => exact left
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,fresh,grow⟩ := good
    rw [run,inserted on fresh] at skip
    have other : x*y ∉ t :=
      fun h => fresh (skip (mem_inter.mpr ⟨h,(sizeOf grow).2 (mem_insert_self ..)⟩))
    rw [run,run,inserted on fresh,inserted (enabledMore left on) other]
    apply ih (insert_subset_insert _ left) grow
    intro a h
    obtain ⟨p,q⟩ := mem_inter.mp h
    rcases mem_insert.mp p with e|m
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (skip (mem_inter.mpr ⟨m,q⟩))

theorem firstResponse (left : s ⊆ t) (right : s ⊆ u) (base : t ∩ u = s) (can : fills s t u)
    (good : adding s L) (time : L.length ≤ n) (ok : goal ⊆ run s L)
    (used : ¬t ∩ run s L ⊆ s) : once t u goal n := by
  obtain ⟨z,m,out⟩ := not_subset.mp used
  obtain ⟨present,has⟩ := mem_inter.mp m
  obtain ⟨x,y,off,on,eq⟩ := can z present out
  have absent : z ∉ u := by
    intro inU
    exact out (by rw [← base];exact mem_inter.mpr ⟨present,inU⟩)
  obtain ⟨A,h,e⟩ := saveFirst out good has
  have sub : insert z s ⊆ step u x y := by
    rw [inserted on (fun g => absent (eq ▸ g)),eq]
    exact insert_subset_insert _ right
  have plan : within (insert z s) goal A.length := ⟨A,le_rfl,by rw [e];exact ok⟩
  obtain ⟨B,b,first⟩ := more (insert_subset present left) plan
  obtain ⟨C,c,second⟩ := more sub plan
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨.ask x y (fixed C) (fixed B),.fork ..,?_,?_⟩
    · rw [finish,path,if_neg off,fixedPath _ _ _ (by omega),run,step,if_neg off]
      exact first
    rw [finish,path,if_pos on,fixedPath _ _ _ (by omega),run]
    exact second

theorem manyTraces (base : t ∩ u = s) (tu : fills s t u) (ut : fills s u t)
    (old : within s goal n) : once t u goal n := by
  have left : s ⊆ t := by rw [← base]; exact inter_subset_left
  have right : s ⊆ u := by rw [← base]; exact inter_subset_right
  obtain ⟨L,k,g⟩ := old
  obtain ⟨M,add,b,e⟩ := harvest (Subset.refl s) L
  have gets : goal ⊆ run s M := by rw [e];exact (g.trans (endSub ..)).trans subset_union_right
  have time := b.trans k
  by_cases l : t ∩ run s M ⊆ s
  · by_cases r : u ∩ run s M ⊆ s
    · refine ⟨fixed M,.fixedOnly _,?_,?_⟩
      · rw [finish,fixedPath _ _ _ time];exact gets.trans (avoidMany left add l)
      rw [finish,fixedPath _ _ _ time];exact gets.trans (avoidMany right add r)
    exact (firstResponse right left (by rw [inter_comm,base]) ut add time gets r).flip
  exact firstResponse left right base tu add time gets l

end JointDecision.Attempts.Futures
