import MoreTimeEarlier

/-! Remove every demand at earlier times. If all inherited uses
at time two have to be covered, the earlier requirements follow
in this example. For a smaller list of demands they need not. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

variable {s t : State M}

theorem atMostEight (h : builds s t) : s.card ≤ 8 ∧ t.card ≤ 8 := by
  obtain ⟨tree,rfl,rfl⟩ := h
  have generic (u : State M) (sizeU : u.card = 5) : (finish u 3 tree).card ≤ 8 := by
    have b := size u 3 tree
    have cap := changes u (path u 3 tree)
    have sub := card_le_card (endSub u (path u 3 tree))
    unfold finish;omega
  exact ⟨generic _ (by decide),generic _ (by decide)⟩

theorem twoMore (small : s.card ≤ 8) :
    ∃ x y, x ≠ y ∧ x ∉ s ∧ y ∉ s ∧ canMake stock x ∧ canMake stock y ∧ x ∉ stock ∧ y ∉ stock := by
  have extra := le_card_sdiff (stock ∪ s) expanded
  have maxed := card_union_le stock s
  have one : expanded.card = 23 := by decide
  have old : stock.card = 6 := by decide
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (expanded \ (stock ∪ s)).card by omega)
  have item (u : M) (h : u ∈ expanded \ (stock ∪ s)) : u ∉ s ∧ canMake stock u := by
    obtain ⟨yes,no⟩ := mem_sdiff.mp h
    exact ⟨fun hs => no (mem_union.mpr (.inr hs)),
      ((inRound stock u).mp yes).resolve_left (fun m => no (mem_union.mpr (.inl m)))⟩
  exact ⟨x,y,ne,(item x hx).1,(item y hy).1,(item x hx).2,(item y hy).2,
    fun m => (mem_sdiff.mp hx).2 (mem_union.mpr (.inl m)),
    fun m => (mem_sdiff.mp hy).2 (mem_union.mpr (.inl m))⟩

theorem useBoth {x y : M} (a : canMake stock x) (b : canMake stock y) :
    within stock (insert x (insert y stock)) 2 := by
  obtain ⟨u,hu,v,hv,act,rfl⟩ := a
  exact thenMake (inOne b) (produce (enabledMore (subset_insert ..) ⟨hu,hv,act⟩))

theorem oldItems (small : s.card ≤ 8)
    (all : ∀ g : Uses, within s g.val 2) : stock ⊆ s := by
  obtain ⟨x,y,diff,xs,ys,cx,cy,x0,y0⟩ := twoMore small
  obtain ⟨L,len,done⟩ := all ⟨_,useBoth cx cy⟩
  change insert x (insert y stock) ⊆ run s L at done
  have allX := done (mem_insert_self ..)
  have allY := done (mem_insert_of_mem (mem_insert_self ..))
  have yet := startSub s L
  have final := endSub s L
  have bound := changes s L
  have fits := card_le_card final
  have sub : insert x (insert y s) ⊆ seen s L :=
    insert_subset (final allX) (insert_subset (final allY) yet)
  have eq : insert x (insert y s) = seen s L := by
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_notMem (show x ∉ insert y s by simp [diff,xs]),card_insert_of_notMem ys]
    omega
  -- x and y are forced products, neither is an item of the original stock.
  intro z hz
  have e := final (done (mem_insert_of_mem (mem_insert_of_mem hz)))
  rw [← eq] at e
  rcases mem_insert.mp e with zx|inY
  · exact (x0 (zx ▸ hz)).elim
  exact (mem_insert.mp inY).resolve_left (fun zy => y0 (zy ▸ hz))

def allAtTwo (s t : State M) : Prop := ∀ g : Uses, serves s t g.val 2

theorem everyEarlier {z : M} (sub : stock ⊆ s) (small : (insert z s).card ≤ 8)
    (out : z ∉ s) (h : allAtTwo s (insert z s)) :
    retainsUpTo stock s (insert z s) 1 := by
  rw [neverInOne sub out]
  intro made
  obtain ⟨w,_,_,notHere,_,can,_⟩ := twoMore small
  have yes := h ⟨_,useBoth made can⟩
  change common s z (insert z (insert w stock)) 2 at yes
  rcases forcedChoice out yes with ⟨L,_,good,miss⟩|⟨L,k,good⟩
  · exact miss (endSub _ _ (good (mem_insert_self ..)))
  have fits := oneProduct out (goal := insert z (insert w stock))
    (mem_insert_self ..) ⟨L,by omega,good⟩
  exact notHere (fits (mem_insert_of_mem (mem_insert_self ..)))

theorem stillImpossible (h : builds s t) (f : short s t) : ¬allAtTwo s t := by
  intro old
  obtain ⟨l,r⟩ := atMostEight h
  have ls := oldItems l (fun g =>
    let ⟨p,a,_⟩ := old g
    ⟨_,size ..,a⟩)
  have rs := oldItems r (fun g =>
    let ⟨p,_,b⟩ := old g
    ⟨_,size ..,b⟩)
  have sa : sr 6 ∈ stock := by decide
  have sb : sr 4 ∈ stock := by decide
  have ne : (sr 6 : M) ≠ sr 4 := by decide
  have pick := forcedCommon (ls sa) (ls sb) (rs sa) (rs sb) ne h.linked f
  obtain ⟨z,out,_,poss⟩ := oneMissing (subset_inter ls rs sa) (subset_inter ls rs sb)
    ne inter_subset_left inter_subset_right pick.1
  have one : retainsUpTo stock s t 1 := by
    rcases poss with ⟨a,b⟩|⟨a,b⟩
    · have h' : allAtTwo (s ∩ t) (insert z (s ∩ t)) := (congrArg₂ allAtTwo a b).mp old
      have ok := everyEarlier (subset_inter ls rs) (b ▸ r) out h'
      exact (congrArg₂ (fun u v => retainsUpTo stock u v 1) a b).mpr ok
    have reverse : allAtTwo t s := fun g => servesComm.mp (old g)
    have h' : allAtTwo (s ∩ t) (insert z (s ∩ t)) := (congrArg₂ allAtTwo b a).mp reverse
    have ok := everyEarlier (subset_inter ls rs) (a ▸ l) out h'
    exact (congrArg₂ (fun u v => retainsUpTo stock u v 1) a b).mpr ok.symm
  obtain ⟨sign,x⟩ := onlyTwo ⟨h,one⟩ f
  exact (sideMeaning x (fun _ => True)).mp (fun g _ => old g)
    ⟨exampleUse sign,trivial,dangerous sign⟩


/-- The same statement fails when only two selected uses are
requested without retaining every one-attempt opportunity. Let
A return temporarily. Both requests now fit the short deadline. -/
def returnA : State M := insert d.a stock
def returnPlan : Plan M :=
  .ask (sr 4) (r 2) (fixed [(r 4,sr 4)]) (fixed [(r 2,sr 6)])

theorem noEarlierDemand :
    buildsBy 2 returnA stock ∧ builds returnA stock ∧
    short returnA stock ∧ (∀ sign, serves returnA stock (wish sign) 2) ∧
    ¬retainsUpTo stock returnA stock 1 := by
  have can : builds returnA stock := ⟨returnPlan,by decide,by decide⟩
  refine ⟨⟨returnPlan,by decide,by decide⟩,can,?_,?_,?_⟩
  · exact (whenUseful (s := stock) (a := sr 6) (b := sr 4) (z := d.a)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) can.linked).mpr (by decide)
  · intro sign;exact ⟨fixed (together sign),by cases sign <;> decide,by cases sign <;> decide⟩
  intro all
  exact (neverInOne (Subset.refl stock) (by decide : d.a ∉ stock)).mp all.symm (by decide)

end InTime.Arrivals.Remainder
