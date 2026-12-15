import TheSameTest

/-! The two orders can lead to equal inventories. The distinction is
usable after the originating links have gone. No address from the
first episode is supplied to the response mechanism in the second. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] {w : Trial H}
  (h : Valid w) {p : Finset H} (g : ∀ q ∈ p, w.viable q)
  {q : H} (b : q ∈ p) (m : w.v*q*q = w.x)
  (n : q*(w.x*q) ∉ (w.left p).here) {r : H} (c : r ∈ p) (i : Bool)

include h g b m
theorem Valid.not_in_test {r : H} (c : r ∈ p) :
    ¬touches (w.v*q) (w.testPair q) ∧
    ¬touches (w.v*q) (w.retell r).answer := by
  have z := (h.retarget (g q b)).mpr m
  have a := (z.lies_apart (g q b).1).2.1
  have y := (z.off (g r c).1).1
  exact ⟨fun u => u.elim a (z.off (g q b).1).1,
    fun u => ((in_place ..).mp u).elim y (Ne.symm z.separate.2.2.2.2.2.2.2.2.1)⟩

include n
theorem Valid.peer_recognizes :
    eligible i (w.touched p q q) q (w.retell q).answer := by
  have k := (g q b).1
  have y := (h.retarget (g q b)).mpr m
  have a : (w.testPair q) ∈ (w.touched p q q).parents := mem_insert_self ..
  have u : w.x*q ≠ q := fun t => (h.off k).2.2.2.2 (t.symm ▸ k)
  refine ⟨fun t => ((in_place ..).mp t).elim u (Ne.symm (h.lies_apart k).2.2.1),?_⟩
  split
  · refine ⟨_,a,.inl rfl,?_⟩
    rw [show otherEnd q (w.testPair q) = w.x*q by simp [otherEnd,testPair]]
    exact (in_place ..).mpr (.inl rfl)
  · refine ⟨w.testPair q,mem_filter.mpr ⟨a,?_⟩,.inl rfl⟩
    rw [y.returns]
    exact ⟨(h.not_in_test g b m b).1,
      fun e => n ((show q*(w.x*q) = w.v*q from e).symm ▸ (show w.v*q ∈ (w.left p).here from (h.can_enter (g q b) b).1))⟩

include c
theorem Valid.what_was_kept :
    wake (full i) (w.touched p q r) (w.retell q).answer =
      if r = q then {(w.x,q)} else ∅ := by
  obtain ⟨z,k,t,l⟩ := clean_test (w := w) (q := q) (p := p) r
  have y := (h.retarget (g q b)).mpr m
  have v : child (w.retell q).answer = w.v*q := y.returns
  obtain ⟨a,d,e⟩ := h.next_loss g b m r
  obtain ⟨u,j⟩ := h.not_in_test g b m c
  have o : otherEnd (w.v*q) (w.retell q).reply = q := by simp [otherEnd,retell,reply]
  have s : substitute (w.v*q) (w.retell q).reply = (w.x,q) := by
    simp [substitute,otherEnd,place,retell,reply,child,m]
  rw [only_immediate _ _ k t l]
  ext f
  rw [only_at_the_break,z,v]
  constructor
  · rintro ⟨_,_,_,f,hf,nf,_,rfl⟩
    rcases mem_insert.mp hf with rfl|hf
    · exact (u nf).elim
    rcases mem_insert.mp hf with rfl|hf
    · have eq : r = q := by
        rcases nf with w₁|w₂
        · exact mul_left_cancel w₁
        · exact ((y.lies_apart (g r c).1).2.1 w₂).elim
      subst r
      simp [s]
    · rw [mem_singleton] at hf; exact (j (hf ▸ nf)).elim
  · split
    next x =>
      subst r
      rw [mem_singleton]
      rintro rfl
      exact ⟨a,v ▸ d,e,(w.retell q).reply,by simp,.inl rfl,
        o.symm ▸ h.peer_recognizes g b m n i,s⟩
    · exact fun t => (notMem_empty f t).elim

theorem Valid.test_changes_action :
    go (full i) (w.remade p r) (w.testPair q) = (w.touched p q r,∅) ∧
    enabled (w.touched p q r).here (w.retell q).answer.1 (w.retell q).answer.2 ∧
    (w.testEnd p q r).here = (w.testEnd p q q).here ∧
    enabled (w.testEnd p q r).here w.x q ∧
    (Enabled (process (full i)) (go (full i) (w.touched p q r) (w.retell q).answer)
      (w.x,q) ↔ r = q) := by
  obtain ⟨a,_,d⟩ := h.next_loss g b m r
  refine ⟨h.same_test g b r i n,a,?_,d,?_⟩
  · rw [testEnd,testEnd,matter,matter]; rfl
  · rw [permits,h.what_was_kept g b m n c i]
    split <;> simp_all only [mem_singleton,notMem_empty]

end Composite.Ties.Return.Trial
