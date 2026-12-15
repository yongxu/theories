import WhatIsImplicit

/-! No group table is needed. Two possible deliveries each lack
all n requested items. The third has everything common to those
two, and exactly one of the n. At the tight deadline, having one
already can itself make a common policy impossible. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t v g : State G}
    {x y z : G} {n : ℕ} {p q : Plan G}

theorem fullCost (sz : g.card = n+1) (absent : Disjoint g s)
    (yes : g ⊆ finish s n p) : False := by
  have bound := needTime (s := s) (n := n) (g := g) ⟨_,size ..,yes⟩
  rw [sdiff_eq_self_of_disjoint absent,sz] at bound
  omega

theorem mustAddOne (sz : g.card = n+1) (absent : Disjoint g s)
    (yes : g ⊆ finish s (n+1) (.ask x y p q)) : enabled s x y ∧ x*y ∈ g := by
  rw [finish,path,run] at yes
  by_cases on : enabled s x y
  · refine ⟨on,?_⟩
    by_contra no
    exact fullCost sz ((disjoint_insert_right.mpr ⟨no,absent⟩).mono_right
      (onlyProduct s x y)) yes
  rw [step,if_neg on,if_neg on] at yes
  exact (fullCost sz absent yes).elim

theorem noRoom (sz : g.card = n) (a : Disjoint g s) (b : Disjoint g t)
    (sub : s ∩ t ⊆ v) (here : z ∈ g) (already : z ∈ v)
    (only : ∀ w ∈ g, w ∈ v → w = z)
    (l : g ⊆ finish s n p) (r : g ⊆ finish t n p) (extra : g ⊆ finish v n p) : False := by
  induction n generalizing s t v g p with
  | zero => exact (card_pos.mpr ⟨z,here⟩).ne' sz
  | succ n ih =>
    cases p with
    | stop => exact disjoint_left.mp a here (l here)
    | ask x y hit miss =>
      obtain ⟨first,product⟩ := mustAddOne sz a l
      have second := (mustAddOne sz b r).1
      have on : enabled v x y :=
        ⟨sub (mem_inter.mpr ⟨first.1,second.1⟩),sub (mem_inter.mpr ⟨first.2.1,second.2.1⟩),
         first.2.2⟩
      rw [finish,path,if_pos on,run] at extra
      by_cases known : x*y ∈ v
      · have allOut : Disjoint g (step v x y) := by
          rw [step,if_pos on,Composite.flip,if_pos known]
          exact disjoint_left.mpr fun w m h => (mem_erase.mp h).1
            ((only w m (mem_erase.mp h).2).trans (only _ product known).symm)
        exact fullCost sz allOut extra
      rw [inserted on known] at extra
      rw [finish,path,if_pos first,run,inserted first
        (fun h => disjoint_left.mp a product h)] at l
      rw [finish,path,if_pos second,run,inserted second
        (fun h => disjoint_left.mp b product h)] at r
      have div {u : State G} (d : Disjoint g u) :
          Disjoint (g.erase (x*y)) (insert (x*y) u) :=
        disjoint_insert_right.mpr ⟨notMem_erase _ _,d.mono_left (erase_subset ..)⟩
      have common : insert (x*y) s ∩ insert (x*y) t ⊆ insert (x*y) v := by
        intro w h
        obtain ⟨l1,r1⟩ := mem_inter.mp h
        by_cases k : w = x*y
        · exact mem_insert.mpr (.inl k)
        exact mem_insert_of_mem (sub (mem_inter.mpr ⟨(mem_insert.mp l1).resolve_left k,
          (mem_insert.mp r1).resolve_left k⟩))
      apply ih (g := g.erase (x*y)) (p := hit) (s := insert (x*y) s) (t := insert (x*y) t)
        (v := insert (x*y) v) (by rw [card_erase_of_mem product,sz];omega)
        (div a) (div b) common (mem_erase.mpr ⟨fun e => known (e ▸ already),here⟩)
        (mem_insert_of_mem already) _ ((erase_subset ..).trans l)
        ((erase_subset ..).trans r) ((erase_subset ..).trans extra)
      intro w m h
      exact only w (mem_erase.mp m).2 ((mem_insert.mp h).resolve_left (mem_erase.mp m).1)

end JointDecision.Attempts.Futures
