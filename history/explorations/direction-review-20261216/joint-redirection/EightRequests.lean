import WhenBothPartnersArePresent

/-! How few two-attempt requests can actually conflict? The two
recipients need not initially have either partner. Demands concern
only simultaneity at time two. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

def pairAt : Fin 8 → State M
  | 0 => {sr 10, sr 16}
  | 1 => {sr 8, r 9}
  | 2 => {sr 2, sr (-4)}
  | 3 => {r 5, r (-5)}
  | 4 => {r 7, r (-7)}
  | 5 => {r (-2), sr 12}
  | 6 => {sr 0, r 1}
  | 7 => {sr 0, r (-1)}

def partners : State M := {sr 6,sr 4}
def eight (i : Fin 8) := pairAt i ∪ partners

def oldScript : Fin 8 → Script M
  | 0 => [(sr 4,r 6),(sr 10,r 6)]
  | 1 => [(sr 4,r 4),(sr (-1),sr 8)]
  | 2 => [(r 2,sr 4),(r 6,sr 2)]
  | 3 => [(sr (-1),sr 4),(sr 4,sr (-1))]
  | 4 => [(sr (-1),sr 6),(sr 6,sr (-1))]
  | 5 => [(sr 6,sr 4),(sr 6,r 6)]
  | 6 => [(r 4,sr 4),(sr (-1),sr 0)]
  | 7 => [(r 4,sr 4),(sr 0,sr (-1))]

theorem wasPossible (i : Fin 8) : within stock (eight i) 2 :=
  ⟨oldScript i,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

def lastIndex (i : Bool) : Fin 8 := if i then 6 else 7

def firstSix (s t : State M) := ∀ j : Fin 8, j.val < 6 → serves s t (eight j) 2

theorem forcesEach {s : State M} (x : M) (hx : x ∈ stock)
    (bound : (s \ stock).card ≤ 3)
    (get : ∀ j : Fin 8, j.val < 6 → within s (insert x (pairAt j)) 2) : x ∈ s := by
  by_contra no
  have hit (j : Fin 8) (early : j.val < 6) : ¬Disjoint (pairAt j) s := by
    intro d
    have sz : (pairAt j).card = 2 := by fin_cases j <;> decide
    have out : x ∉ pairAt j := by
      have ok : Disjoint stock (pairAt j) := by fin_cases j <;> decide
      exact disjoint_left.mp ok hx
    have ev : Disjoint (insert x (pairAt j)) s := disjoint_insert_left.mpr ⟨no,d⟩
    have k := needTime (get j early)
    rw [sdiff_eq_self_of_disjoint ev,card_insert_of_notMem out,sz] at k
    contradiction
  rcases onePairAbsent (d := pairAt 0) (e := pairAt 1) (f := pairAt 2) (g := pairAt 3)
      (by decide) (by decide) bound with d|d|d|d
  · exact hit 0 (by decide) d
  · exact hit 1 (by decide) d
  · exact hit 2 (by decide) d
  exact hit 3 (by decide) d

theorem forcesPartners {s : State M} (a : M) (pathTo : within (stock.erase a) s 3)
    (get : ∀ j : Fin 8, j.val < 6 → within s (eight j) 2) :
    sr 6 ∈ s ∧ sr 4 ∈ s := by
  have bound := (card_le_card (sdiff_subset_sdiff
    (Subset.refl s) (erase_subset a stock))).trans (needTime pathTo)
  have each (x : M) (h : x ∈ partners) : x ∈ s := by
    refine forcesEach x ((by decide : partners ⊆ stock) h) bound ?_
    intro j small
    obtain ⟨L,len,has⟩ := get j small
    exact ⟨L,len,(insert_subset (mem_union.mpr (.inr h)) subset_union_left).trans has⟩
  exact ⟨each _ (by decide),each _ (by decide)⟩

theorem forcedBase {s t : State M} (h : builds s t) (six : firstSix s t) (fast : short s t) :
    stock ⊆ s ∧ stock ⊆ t := by
  obtain ⟨tree,x,y⟩ := h
  have left : within (stock.erase (sr 6)) s 3 := ⟨_,size ..,x.symm.subset⟩
  have right : within (stock.erase (sr 4)) t 3 := ⟨_,size ..,y.symm.subset⟩
  obtain ⟨la,lb⟩ := forcesPartners _ left (fun j k => (six j k).each.1)
  obtain ⟨ra,rb⟩ := forcesPartners _ right (fun j k => (six j k).each.2)
  have cs : came s := ⟨sr 6,by decide,la,_,size ..,x⟩
  have ct : came t := ⟨sr 4,by decide,rb,_,size ..,y⟩
  have way := builds.linked (s := s) (t := t) ⟨tree,x,y⟩
  have ne : (sr 6 : M) ≠ sr 4 := by decide
  have pick := forcedCommon la lb ra rb ne way fast
  have ma := mem_inter.mpr ⟨la,ra⟩
  have mb := mem_inter.mpr ⟨lb,rb⟩
  obtain ⟨z,out,_,pos⟩ := JointDecision.Attempts.Futures.oneMissing ma mb ne inter_subset_left inter_subset_right pick.1
  have all : stock ⊆ s ∩ t := by
    rcases pos with ⟨l,r⟩|⟨l,r⟩
    · exact allPresent ma mb out ((congrArg came l).mp cs) ((congrArg came r).mp ct)
        ((congrArg₂ (fun u v => eitherChoice (s ∩ t) u v (sr 6) (sr 4) 2) l r).mp pick)
    exact allPresent ma mb out ((congrArg came r).mp ct) ((congrArg came l).mp cs)
      ((congrArg₂ (fun u v => eitherChoice (s ∩ t) u v (sr 6) (sr 4) 2) r l).mp (exchange pick))
  exact ⟨all.trans inter_subset_left,all.trans inter_subset_right⟩

def passes (C : State M) (z : M) (i : Fin 8) :=
  z ∈ pairAt i → pairAt i ⊆ insert z C

instance (C : State M) (z : M) (i : Fin 8) : Decidable (passes C z i) := by
  unfold passes;infer_instance

theorem passOfUse {C : State M} {z : M} {i : Fin 8} (out : z ∉ C)
    (h : serves C (insert z C) (eight i) 2) : passes C z i := by
  intro has
  have wanted : z ∈ eight i := mem_union.mpr (.inl has)
  rcases forcedChoice out h with ⟨L,_,kept,no⟩|⟨L,n,kept⟩
  · exact (no (endSub _ _ (kept wanted))).elim
  exact subset_union_left.trans (oneProduct out wanted ⟨L,by omega,kept⟩)

/-- The common part is the old stock, possibly with one new
product. Test the multiplication table only on these candidates. -/
def survivesSix (C : State M) (z : M) :=
  z ∉ C ∧ (∀ j : Fin 8, j.val < 6 → passes C z j) ∧
  usable C (sr 6) z ∧ usable C (sr 4) z

instance (C : State M) (z : M) : Decidable (survivesSix C z) := by
  unfold survivesSix;infer_instance

set_option maxHeartbeats 4000000 in
theorem firstPossibility : ∀ w ∈ expanded, ∀ z ∈ expanded,
    survivesSix (insert w stock) z → z = sr 0 := by decide

end InTime.Arrivals.Remainder
