import WhenTheSignalMatters

/-!
Try any ordered pair, then choose the second by hit or miss. Both efforts
are charged. The two sites obey the same receiver rule as before. We ask
for no loss during preparation and the precise old stock at its end.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field
open Composite Finset
open JointDecision.Attempts.Futures.Handoff
open Four

set_option maxRecDepth 4096
variable {s : Scene M} {x y z w : M}

def prepares (s : Scene M) (p : Call M) (q : Bool → Call M) :=
  let r := q (decide (enabled s.stock p.1 p.2))
  let t := touch s p
  let u := touch t r
  silent s [p,r] = true ∧ s.stock ⊆ t.stock ∧ u.stock = s.stock ∧
    both 1 s.stock c f (fires u (c,f))

theorem missed (off : ¬ enabled s.stock x y) : touch s (x,y) = s := by
  simp [touch,step,off]

/-- If the stock was restored but some memory changed, the two
successful contacts must have toggled the same product. -/
theorem sameProduct (safe : s.stock ⊆ (touch s (x,y)).stock)
    (back : (touch (touch s (x,y)) (z,w)).stock = s.stock)
    (changed : touch (touch s (x,y)) (z,w) ≠ s) :
    enabled s.stock x y ∧ x*y ∉ s.stock ∧
    enabled (touch s (x,y)).stock z w ∧ z*w = x*y ∧ z ∈ s.stock := by
  have first : enabled s.stock x y := by
    by_contra off
    rw [missed off] at back changed
    have next : ¬enabled s.stock z w :=
      fun on => ((Composite.forced on).mp rfl).1 back
    exact changed (missed next)
  have second : enabled (touch s (x,y)).stock z w := by
    by_contra off
    rw [missed off] at back
    exact ((Composite.forced first).mp rfl).1 back
  have flip1 : (touch s (x,y)).stock = Composite.flip (x*y) s.stock := if_pos first
  have flip2 : s.stock = Composite.flip (z*w) (touch s (x,y)).stock := back.symm.trans
    (show step _ z w = _ from if_pos second)
  have middle : x*y ∈ (touch s (x,y)).stock ↔ x*y ∉ s.stock := by rw [flip1,target]
  have new : x*y ∉ s.stock := fun m => middle.mp (safe m) m
  have eq : z*w = x*y := by
    by_contra ne
    have final : x*y ∈ s.stock := by
      rw [flip2,other _ (Ne.symm ne)]
      exact middle.mpr new
    exact new final
  refine ⟨first,new,second,eq,?_⟩
  have diff : z ≠ x*y := eq ▸ (different second.2.2).1
  have here := second.1
  rwa [flip1,other _ diff] at here

theorem lastFrom (on : enabled s.stock x y) (m : ((touch s (x,y)).cell z).last = true) :
    (z = y ∧ (s.cell x).odd = true) ∨ (s.cell z).last = true := by
  by_cases r : z = y
  · subst z
    rw [received on] at m
    exact .inl ⟨rfl,m⟩
  right
  by_cases l : z = x
  · subst z
    rw [sent on] at m
    exact m
  by_cases k : z = x*y
  · have reset : (touch s (x,y)).cell z = empty := by
      simp only [touch,if_pos on,if_neg l,if_neg r,if_pos k]
    simp [reset,empty] at m
  rwa [away s z l r k] at m

theorem oddFrom (on : enabled s.stock x y) (m : ((touch s (x,y)).cell z).odd = true)
    (no : (s.cell z).odd = false) : z = x := by
  by_contra l
  by_cases r : z = y
  · subst z
    rw [received on] at m
    exact Bool.false_ne_true (no.symm.trans m)
  by_cases k : z = x*y
  · have reset : (touch s (x,y)).cell z = empty := by
      simp only [touch,if_pos on,if_neg l,if_neg r,if_pos k]
    simp [reset,empty] at m
  rw [away s z l r k] at m
  exact Bool.false_ne_true (no.symm.trans m)

set_option maxHeartbeats 2000000 in
/-- A sender to f that could safely make a fresh item has an even
left count at this point. This checks only the eleven real candidates. -/
theorem evenAtFirst :
    ∀ x ∈ formed.stock, x*f ≠ f*x → x*f ∉ formed.stock → (formed.cell x).odd = false := by
  decide

theorem mustRepeat {q : Bool → Call M} (ok : prepares formed (x,y) q) :
    ∃ i ∈ formed.stock, i*f ≠ f*i ∧ i*f ∉ formed.stock ∧ (x,y) = (i,f) ∧ q true = (i,f) := by
  let z := q (decide (enabled formed.stock x y))
  obtain ⟨_,safe,back,need⟩ := ok
  have p := formation.2.2.2
  have reply : fires (touch (touch formed (x,y)) z) (c,f) = true := by
    have uses := (criterion (possible p.present (by decide : enabled fixed c f)) _).mp need
    exact uses.mpr (by rw [products.2.1];exact formation.2.1.symm ▸ Shared.identicalSteps.1)
  simp only [fires,input,Bool.and_eq_true] at reply
  have out := reply.1.2
  have different' : touch (touch formed (x,y)) (z.1,z.2) ≠ formed :=
    fun eq => Bool.false_ne_true (p.clear.symm.trans (eq ▸ out))
  obtain ⟨on,new,again,eq,old⟩ := sameProduct safe back different'
  have atF : f = z.2 ∧ ((touch formed (x,y)).cell z.1).odd = true := by
    apply (lastFrom again out).resolve_right
    intro prev
    obtain ⟨hy,flag⟩ := (lastFrom on prev).resolve_right (by simp [p.clear])
    subst y
    exact Bool.false_ne_true ((evenAtFirst x on.1 on.2.2 new).symm.trans flag)
  have start : (formed.cell z.1).odd = false := by
    apply evenAtFirst _ old
    · rw [atF.1]
      exact again.2.2
    · rw [atF.1,eq]
      exact new
  have first := oddFrom on atF.2 start
  have right : y = f := mul_left_cancel (a := x) (by rw [← eq,first,atF.1])
  subst y
  refine ⟨x,on.1,on.2.2,new,rfl,?_⟩
  have zz : z = (x,f) := Prod.ext first atF.1.symm
  simpa [z,on] using zz

def opposite := touch formed (a,h)

set_option maxHeartbeats 3000000 in
theorem candidates :
    ∀ i ∈ formed.stock, i*f ≠ f*i → i*f ∉ formed.stock →
    (enabled opposite.stock i f →
      fires (touch (touch opposite (i,f)) (i,f)) (c,f) = false) → i = a := by
  decide

theorem unique (p : Call M) (q : Bool → Call M) :
    (∀ L, prepares (arrive L) p q) ↔ p = (a,f) ∧ q true = (a,f) := by
  constructor
  · rintro all
    have first : prepares formed p q := by
      simpa [arrive,history,formed] using all []
    have next : prepares opposite p q := by
      have m : arrive [.second] = opposite := by
        unfold arrive history evolves
        rw [List.foldl_append]
        rfl
      exact m ▸ all [.second]
    obtain ⟨x,y⟩ := p
    obtain ⟨i,here,ne,new,eq,same⟩ := mustRepeat first
    rw [eq] at next
    have hit : i = a := by
      apply candidates i here ne new
      intro on
      have other := (invariant formation.2.2.2 .second).2.2
      have active : enabled opposite.stock c f :=
        possible other.present (by decide)
      have no : v ∉ opposite.stock := by decide
      have condition := (criterion active _).mp next.2.2.2
      simp [on,same,products.2.1,no] at condition
      exact condition
    exact hit ▸ ⟨eq,same⟩
  · rintro ⟨rfl,q1⟩ L
    have ready := (fromStart L).2.2
    have on := possible ready.present (show enabled fixed a f by decide)
    obtain ⟨_,keep,quiet,_⟩ := passage ready
    simp only [prepares,decide_eq_true on,q1]
    exact ⟨quiet,keep,returns _,(correct ready).1⟩

end ContinuationChoice.Encounter.Field
