import WhatBecomesOfTheOthers

/-! After the return, use the same additional contact and then the
same withdrawal on every branch. The new birth joins the parent
of the response and the caller that regenerated its other parent. -/
namespace Composite.Ties.Return
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H]

theorem no_old_ends {s : Scene H} (e : Call H)
    (c : s.cuts = ∅) (n : s.calls = ∅) (l : s.later = ∅) :
    (act s e).calls = ∅ ∧ (act s e).later = ∅ := by
  have z : joins s e = ∅ := by simp [joins,c]
  unfold act
  split
  · split <;> simp [cut,born,remove,n,l,z]
  · exact ⟨n,l⟩

theorem only_immediate {s : Scene H} (e : Call H) (i : Bool)
    (c : s.cuts = ∅) (n : s.calls = ∅) (l : s.later = ∅) :
    wake (full i) s e = departing i s e := by
  simp [full,wake,no_signal _ l,options,(no_old_ends e c n l).1]

namespace Trial
variable (w : Trial H)

def testPair (q : H) : Call H := (q,w.x*q)
def touched (p : Finset H) (q r : H) :=
  born (w.remade p r) (w.testPair q)
def testEnd (p : Finset H) (q r : H) :=
  act (w.touched p q r) (w.retell q).answer

variable {w} (h : Valid w) {p : Finset H} (g : ∀ q ∈ p, w.viable q)
  {q : H} (b : q ∈ p) (m : w.v*q*q = w.x)
  (r : H) (i : Bool)
include h g b

theorem Valid.test_active : enabled (w.left p).here (w.testPair q).1 (w.testPair q).2 := by
  have n := (g q b).1
  have u := (h.can_enter (g q b) b).2.1
  have t : w.x*q ∈ (w.left p).here := mem_erase.mpr ⟨(h.off n).2.1,
    mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,n,rfl⟩))⟩
  refine ⟨u,t,fun v => h.vary q n ?_⟩
  have a : q*(w.x*q) = w.x*q*q := v
  rw [← mul_assoc q] at a
  exact (mul_right_cancel a).symm

theorem Valid.same_test (n : q*(w.x*q) ∉ (w.left p).here) :
    go (full i) (w.remade p r) (w.testPair q) = (w.touched p q r,∅) := by
  have a : enabled (w.remade p r).here (w.testPair q).1 (w.testPair q).2 :=
    h.test_active g b
  have x : child (w.testPair q) ∉ (w.remade p r).here := n
  rw [go,only_immediate _ _ rfl rfl rfl,no_birth_trigger i x,act,if_pos a,if_neg x]
  rfl

omit h g b in
theorem clean_test :
    (w.touched p q r).parents =
      {w.testPair q,(w.retell r).reply,(w.retell r).answer} ∧
    (w.touched p q r).cuts = ∅ ∧ (w.touched p q r).calls = ∅ ∧
    (w.touched p q r).later = ∅ := by
  simp [touched,born,remade]

include m

theorem Valid.next_loss :
    let t := w.touched p q r
    let y := (w.retell q).answer
    enabled t.here y.1 y.2 ∧ child y ∈ t.here ∧
    enabled (w.testEnd p q r).here w.x q := by
  have z := (h.retarget (g q b)).mpr m
  have a := h.test_active g b
  have l := h.can_enter (g q b) b
  have j : w.z ∈ (w.left p).here :=
    mem_erase.mpr ⟨h.separate.2.2.2.2.2.1,by simp [many,bare,now,pool]⟩
  have t : w.x ∈ (w.left p).here :=
    mem_erase.mpr ⟨h.separate.2.2.1,by simp [many,bare,now,pool]⟩
  have k : enabled (w.touched p q r).here (w.retell q).answer.1 (w.retell q).answer.2 :=
    orient w.d (mem_insert_of_mem a.2.1) (mem_insert_of_mem j) z.competitive
  have u : child (w.retell q).answer ∈ (w.touched p q r).here :=
    z.returns.symm ▸ (show (w.retell q).u ∈ (w.touched p q r).here from mem_insert_of_mem l.1)
  refine ⟨k,u,?_⟩
  rw [testEnd,act,if_pos k,if_pos u]
  exact ⟨mem_erase.mpr ⟨fun e => (g q b).outside.1 (z.returns.symm.trans e.symm),
      mem_insert_of_mem t⟩,
    mem_erase.mpr ⟨fun e => (g q b).outside.2.2.2 (by rw [← show child (w.retell q).answer = w.v*q from z.returns,← e]; exact (g q b).1),mem_insert_of_mem l.2.1⟩,h.vary q (g q b).1⟩

end Trial
end Composite.Ties.Return
