import HowLittleWasNeeded

/-! Before/after inventories and birth records do not say who
participated. The very same withdrawal can be realized by two
different actual contacts. Their next requests are disjoint. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)
def across (q : H) : Call H := (w.strike q*q,q)

variable {w} (h : Valid w) {q : H} (k : Pairing w q)
include h k

theorem Valid.other_actors :
    let s := w.edge q true
    let e := w.bounce (w.strike q)
    enabled s.here e.1 e.2 ∧ child e ∈ s.here ∧ Visible (asScene (net s)) e := by
  obtain ⟨b,_⟩ := h.could_interact k
  have n : child (w.bounce (w.strike q)) ∈ (w.edge q true).here := by
    rw [(h.twin k.member).1]
    exact (h.still_happens k true).2.1
  refine ⟨⟨(mem_erase.mp b.1).2,(mem_erase.mp b.2.1).2,b.2.2⟩,n,?_⟩
  intro _ _
  rw [(h.twin k.member).1]
  have u : (w.x,w.strike q) ∈ (w.edge q true).parents :=
    mem_insert_of_mem ((w.kept_iff ..).mpr
      ⟨(w.residual_iff ..).mpr (.inr ⟨_,k.member,rfl⟩),.inl rfl⟩)
  have d : (w.x,w.strike q) ∈
      (view (asScene (net (w.edge q true))) (pair (w.bounce (w.strike q)))).parents :=
    mem_filter.mpr ⟨u,.inl (mem_insert_self ..)⟩
  have t : w.strike q ∈ family (w.x,w.strike q) :=
    mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  exact mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨_,d,t⟩))))

theorem Valid.across_at_q : eligible false (w.edge q true) q (w.bounce (w.strike q)) := by
  have n : w.x*w.strike q ≠ q :=
    fun e => (h.off k.member).2.2.2.2 (e.symm ▸ k.meets.1)
  have a := (h.lies_apart k.meets.1).1
  have t := (h.twin k.member).1
  have b : w.x*q ≠ w.strike q :=
    fun e => (h.off k.meets.1).2.2.2.2 (e.symm ▸ k.member)
  refine ⟨fun u => u.elim (Ne.symm a) n,?_⟩
  change remains _ _ _
  rw [remains,t]
  exact ⟨(w.x,q),mem_filter.mpr ⟨k.carrying_q true,
    fun u => u.elim (Ne.symm (h.lies_apart k.member).1) k.apart,b⟩,.inr rfl⟩

theorem Valid.crossed :
    react (net (w.edge q true)) (w.bounce (w.strike q)) = (net (w.apart q),{w.across q}) := by
  let s := w.edge q true
  let e := w.bounce (w.strike q)
  have v : child e = w.strike q := (h.twin k.member).1
  obtain ⟨b,c,a⟩ := h.other_actors k
  obtain ⟨m,n,_⟩ := h.still_happens k true
  have z : net (act s e) = net (w.apart q) := by
    rw [← h.no_historical_difference k true]
    change net (act s (w.bounce (w.strike q))) = net (act (w.edge q true) (w.retell q).reply)
    unfold s
    rw [act,if_pos b,if_pos c,act,if_pos m,if_pos n]
    simp only [net,cut,remove,(h.twin k.member).1]
    rfl
  have u : offered false s e = {w.across q} := by
    have j : substitute (w.strike q) (w.together q) = w.across q := by
      simp [together,substitute,place,child,otherEnd,across]
    ext f
    rw [offered,v,mem_image,mem_singleton]
    constructor
    · rintro ⟨g,part,rfl⟩
      obtain ⟨r,t,d⟩ := mem_filter.mp part
      rcases mem_insert.mp r with rfl|p
      · exact j
      obtain ⟨l,_,_,_,x,o⟩ := h.lies_apart k.member
      rcases (w.residual_iff ..).mp ((w.kept_iff ..).mp p).1 with rfl|⟨y,_,rfl⟩
      · exact (t.elim (Ne.symm x) (Ne.symm o)).elim
      · rw [show otherEnd (w.strike q) (w.x,y) = w.x by simp [otherEnd,Ne.symm l]] at d
        exact (d.1 (.inl rfl)).elim
    · rintro rfl
      exact ⟨w.together q,mem_filter.mpr ⟨mem_insert_self ..,.inl rfl,by
        rw [show otherEnd (w.strike q) (w.together q) = q by simp [together,otherEnd]]
        exact h.across_at_q k⟩,j⟩
  have d := (h.throughout k true).2.1
  rw [d.direct a,d.bare_offer _ b c]
  exact Prod.ext z u

theorem Valid.participation_needed (predict : Net H → Net H → Marks H) :
    let b := net (w.edge q true)
    let first := react b (w.retell q).reply
    let other := react b (w.bounce (w.strike q))
    first.1 = other.1 ∧
    ¬ (predict b first.1 = first.2 ∧ predict b other.1 = other.2) := by
  dsimp only
  rw [h.local_difference k,h.crossed k]
  refine ⟨rfl,?_⟩
  rintro ⟨m,n⟩
  have k₁ : ({w.bounce (w.strike q)} : Marks H) = {w.across q} := m.symm.trans n
  have x := congrArg Prod.snd (Finset.singleton_inj.mp k₁)
  exact (h.off k.member).2.2.2.2 ((show w.x*w.strike q = q from x).symm ▸ k.meets.1)

end Composite.Ties.Return.Trial
