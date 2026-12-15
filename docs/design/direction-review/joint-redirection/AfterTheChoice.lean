import SeenByAnother
import WhichRecord

/-! When the same partner is left, can even a one-call observer
distinguish which came first? Nobody has required the other material
to return to its initial state, or specified what may remain. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset JointDecision.Hidden.Delivery
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t u v : State G}
    {a b x y : G} {p q : Plan G}

def drops (a b : G) (s : State G) := a ∉ s ∧ b ∈ s

def differentEnds (s t : State G) (a b : G) (p : Plan G) (n : ℕ) :=
  drops a b (finish s n p) ∧ drops b a (finish t n p)

def forgets (s t : State G) (a b : G) (n : ℕ) :=
  ∃ p q, differentEnds s t a b p n ∧ differentEnds s t b a q n ∧
    sameHits (finish s n p) (finish t n q) ∧ sameHits (finish t n p) (finish s n q)

theorem productOfDrop (present : a ∈ s) (gone : a ∉ step s x y) :
    enabled s x y ∧ x*y = a := by
  constructor
  · by_contra off;rw [step,if_neg off] at gone; exact gone present
  by_contra h
  exact gone ((notChanged s (Ne.symm h)).mpr present)

theorem lastDrop (present : a ∈ s) (gone : a ∉ finish s 1 p) : finish s 1 p = s.erase a := by
  cases p with
  | stop => exact (gone present).elim
  | ask x y yes no =>
    obtain ⟨on,eq⟩ := productOfDrop (x := x) (y := y) present gone
    rw [finish,path,path,run,run,step,if_pos on,eq,Composite.flip,if_pos present]

theorem cannotStartTogether (sa : a ∈ s) (sb : b ∈ s) (ta : a ∈ t) (tb : b ∈ t)
    (ne : a ≠ b) (l : enabled s x y) (r : enabled t x y)
    (hd : differentEnds s t a b (.ask x y p q) 2) : False := by
  unfold differentEnds at hd
  rw [finish,finish,path,path,if_pos l,if_pos r,run,run] at hd
  change drops a b (finish (step s x y) 1 p) ∧ drops b a (finish (step t x y) 1 p) at hd
  have stay (u : State G) (ready : enabled u x y) (ma : a ∈ u) (mb : b ∈ u)
      (out : drops a b (finish (step u x y) 1 p)) : x*y ≠ b := by
    intro hit
    have m : a ∈ step u x y := (notChanged _ (hit.symm ▸ ne)).mpr ma
    have back := (leaveAlone (show close (step u x y) (finish (step u x y) 1 p) from
      ⟨_,size ..,rfl⟩) ne m out.1).mpr out.2
    rw [step,if_pos ready,hit,target] at back
    exact back mb
  have nb := stay s l sa sb hd.1
  have na : x*y ≠ a := by
    intro hit
    have m : b ∈ step t x y := (notChanged _ (hit.symm ▸ ne.symm)).mpr tb
    have back := (leaveAlone (show close (step t x y) (finish (step t x y) 1 p) from
      ⟨_,size ..,rfl⟩) ne.symm m hd.2.1).mpr hd.2.2
    rw [step,if_pos r,hit,target] at back
    exact back ta
  have z := (notChanged s na.symm).mpr sa
  have w := (notChanged t nb.symm).mpr tb
  cases p with
  | stop => exact hd.1.1 z
  | ask i j _ _ =>
    exact ne ((productOfDrop (x := i) (y := j) z hd.1.1).2.symm.trans
      (productOfDrop (x := i) (y := j) w hd.2.1).2)

/-- One side misses the first call. It can only remove the specified
partner, leaving all other material untouched. The other side has at
least one item that is missing here. -/
theorem missedStart (sa : a ∈ s) (sb : b ∈ s) (ta : a ∈ t) (tb : b ∈ t)
    (ne : a ≠ b) (hd : differentEnds s t a b p 2) :
    (finish s 2 p = s.erase a ∧ ¬t ⊆ s) ∨
    (finish t 2 p = t.erase b ∧ ¬s ⊆ t) := by
  cases p with
  | stop => exact (hd.1.1 sa).elim
  | ask x y yes no =>
    have cannot := cannotStartTogether sa sb ta tb ne (p := yes) (q := no) (x := x) (y := y)
    unfold differentEnds at hd
    by_cases l : enabled s x y
    · have r : ¬enabled t x y := fun r => cannot l r hd
      right
      refine ⟨?_,fun sub => r (enabledMore sub l)⟩
      have absent := hd.2.1
      rw [finish,path,if_neg r,run,step,if_neg r] at absent ⊢
      exact lastDrop tb absent
    left
    rw [finish,path,if_neg l,run,step,if_neg l] at hd ⊢
    refine ⟨lastDrop sa hd.1.1,?_⟩
    intro sub
    have r : ¬enabled t x y := fun r => l (enabledMore sub r)
    rw [finish,path,if_neg r,run,step,if_neg r] at hd
    cases no with
    | stop => exact hd.1.1 sa
    | ask i j _ _ =>
      exact ne ((productOfDrop (x := i) (y := j) sa hd.1.1).2.symm.trans
        (productOfDrop (x := i) (y := j) tb hd.2.1).2)


theorem comparable (sa : a ∈ s) (ta : a ∈ t) (extra : ¬t ⊆ s)
    (done : finish t 2 q = s.erase a) : s ⊆ t := by
  have work := changes t (path t 2 q)
  have lasts := endSub t (path t 2 q)
  change finish t 2 q ⊆ _ at lasts
  change 2 * _ ≤ _ + _ + (finish t 2 q).card at work
  have first := startSub t (path t 2 q)
  rw [done,card_erase_of_mem sa] at work
  rw [done] at lasts
  have allS : s ⊆ seen t (path t 2 q) := by
    rw [← insert_erase sa]
    exact insert_subset (first ta) lasts
  have larger := card_lt_card (show s ⊂ seen t (path t 2 q) from
    ⟨allS,fun back => extra (first.trans back)⟩)
  by_contra no
  have also := card_lt_card (show t ⊂ seen t (path t 2 q) from
    ⟨first,fun back => no (allS.trans back)⟩)
  have b := size t 2 q
  have positive := card_pos.mpr ⟨_,sa⟩
  omega

theorem forgets.exchange {n : ℕ} (h : forgets s t a b n) : forgets t s a b n := by
  obtain ⟨p,q,lp,lq,a,b⟩ := h
  exact ⟨q,p,⟨lq.2,lq.1⟩,⟨lp.2,lp.1⟩,fun x y => (a x y).symm,fun x y => (b x y).symm⟩

theorem forcedEnds (sa : a ∈ s) (sb : b ∈ s) (ne : a ≠ b)
    (way : connected s t) (on : s ⊆ t) (h : forgets s t a b 2) :
    eitherChoice s s t a b 2 := by
  obtain ⟨p,q,lp,lq,l,r⟩ := h
  have left := ((missedStart sa sb (on sa) (on sb) ne lp).resolve_right
    (fun no => no.2 on)).1
  have right := ((missedStart sb sa (on sb) (on sa) ne.symm lq).resolve_right
    (fun no => no.2 on)).1
  have stepL := (equalOfHits ((connected.after p 2).symm.trans
    (way.trans (connected.after q 2)))).mp l
  have stepR := (equalOfHits ((connected.after p 2).symm.trans
    (way.symm.trans (connected.after q 2)))).mp r
  exact ⟨⟨p,left,stepR.trans right⟩,⟨q,right,stepL.symm.trans left⟩⟩

/-- With two attempts the only possible common residue is the
intersection of the two deliveries, minus the discarded partner.
Neither an order on the deliveries nor this endpoint was assumed. -/
theorem forcedCommon (sa : a ∈ s) (sb : b ∈ s) (ta : a ∈ t) (tb : b ∈ t)
    (ne : a ≠ b) (way : connected s t) (h : forgets s t a b 2) :
    eitherChoice (s ∩ t) s t a b 2 := by
  obtain ⟨p,q,first,other,l,r⟩ := h
  rcases missedStart sa sb ta tb ne first with ⟨x,out⟩|⟨x,out⟩
  · have e := (equalOfHits ((connected.after p 2).symm.trans
      (way.trans (connected.after q 2)))).mp l
    have sub := comparable sa ta out (e.symm.trans x)
    rw [inter_eq_left.mpr sub]
    exact forcedEnds sa sb ne way sub ⟨p,q,first,other,l,r⟩
  have e := (equalOfHits ((connected.after p 2).symm.trans
    (way.symm.trans (connected.after q 2)))).mp r
  have sub := comparable tb sb out (e.symm.trans x)
  rw [inter_eq_right.mpr sub]
  exact exchange (forcedEnds ta tb ne way.symm sub
    (forgets.exchange ⟨p,q,first,other,l,r⟩))

theorem differentWhenForgotten (sa : a ∈ s) (sb : b ∈ s) (ta : a ∈ t) (tb : b ∈ t)
    (ne : a ≠ b) (way : connected s t) (h : forgets s t a b 2) :
    ∃ z : G, within (s ∩ t) {z} 1 ∧ ¬serves s t {z} 1 := by
  exact lostOne (mem_inter.mpr ⟨sa,ta⟩) (mem_inter.mpr ⟨sb,tb⟩) ne
    inter_subset_left inter_subset_right (forcedCommon sa sb ta tb ne way h).1


theorem comesOff {n : ℕ} (sa : a ∈ s) (sb : b ∈ s) (ne : a ≠ b)
    (ok : eitherChoice s t u a b n) : forgets t u a b n := by
  obtain ⟨⟨p,pa,pb⟩,⟨q,qb,qa⟩⟩ := ok
  have left : drops a b (s.erase a) := ⟨notMem_erase _ _,mem_erase.mpr ⟨ne.symm,sb⟩⟩
  have right : drops b a (s.erase b) := ⟨notMem_erase _ _,mem_erase.mpr ⟨ne,sa⟩⟩
  refine ⟨p,q,?_,?_,?_,?_⟩
  · rw [differentEnds,pa,pb];exact ⟨left,right⟩
  · rw [differentEnds,qb,qa];exact ⟨right,left⟩
  · rw [pa,qa];exact fun _ _ => Iff.rfl
  rw [pb,qb];exact fun _ _ => Iff.rfl

theorem forgetsIff (sa : a ∈ s) (sb : b ∈ s) (ta : a ∈ t) (tb : b ∈ t)
    (ne : a ≠ b) (way : connected s t) :
    forgets s t a b 2 ↔ eitherChoice (s ∩ t) s t a b 2 :=
  ⟨forcedCommon sa sb ta tb ne way,
    comesOff (mem_inter.mpr ⟨sa,ta⟩) (mem_inter.mpr ⟨sb,tb⟩) ne⟩

end JointDecision.Attempts.Futures
