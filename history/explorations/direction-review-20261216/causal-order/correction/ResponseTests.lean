import Init

set_option autoImplicit false

/-!
Lower bounds on reached controller memories separated by differing responses
under identical subsequent receipt sequences.
-/

namespace Intrinsic.Repair.Receipt

universe u

variable {V : Type u}

private theorem neq {x y : V} (p : V → Prop) (on : p x) (off : ¬p y) : x ≠ y :=
  fun h => off (h ▸ on)

private theorem notMemCons {a b : V} {l : List V} (hne : a ≠ b) (hl : a ∉ l) :
    a ∉ b :: l :=
  fun h => (List.mem_cons.mp h).elim hne hl

private theorem nodupCons {a : V} {l : List V} (h : a ∉ l) (hl : l.Nodup) :
    (a :: l).Nodup :=
  List.nodup_cons.mpr ⟨h, hl⟩

private theorem notMemOfPred {a : V} {l : List V} (p : V → Prop)
    (hoff : ¬p a) (hall : ∀ v, v ∈ l → p v) : a ∉ l :=
  fun hmem => hoff (hall a hmem)

private theorem allNil {p : V → Prop} : ∀ v, v ∈ ([] : List V) → p v :=
  fun _ hv => False.elim (List.not_mem_nil hv)

private theorem allCons {a : V} {l : List V} {p : V → Prop}
    (ha : p a) (hl : ∀ v, v ∈ l → p v) : ∀ v, v ∈ a :: l → p v :=
  fun v hv => (List.mem_cons.mp hv).elim (fun h => h.symm ▸ ha) (hl v)

/-- Every memory in the list is reached on a run of the same controller. -/
def ReachedCount (used : V → Prop) (n : Nat) : Prop :=
  ∃ xs : List V, xs.length = n ∧ xs.Nodup ∧ ∀ v, v ∈ xs → used v

theorem distinguish (A R : V → Prop) (Q S : V → V) (x y z i j h w : V)
    (hx : A x ∧ ¬A (Q x) ∧ ¬R (Q x) ∧ ¬R (S (Q x)))
    (hy : ¬A y ∧ ¬R (Q y) ∧ ¬R (S (Q y)))
    (hz : A z ∧ A (Q z) ∧ ¬R (Q z) ∧ ¬R (S (Q z)))
    (hi : ¬R (Q i) ∧ R (S (Q i)))
    (hj : R (Q j)) (hh : R h ∧ R (Q h)) (hw : R w ∧ R (Q w) ∧ R (S w))
    {used : V → Prop}
    (all : used x ∧ used y ∧ used z ∧ used i ∧ used j ∧ used h ∧ used w) :
    ReachedCount used 5 ∧ ((¬R j ∨ ¬R (S h)) → ReachedCount used 6) ∧
       (¬R j → ¬R (S h) → ReachedCount used 7) := by
  let AQ : V → Prop := fun v => A (Q v)
  let RQ : V → Prop := fun v => R (Q v)
  let RS : V → Prop := fun v => R (S v)
  let RSQ : V → Prop := fun v => R (S (Q v))
  let ⟨ux, uy, uz, ui, uj, uh, uw⟩ := all
  have extend : ∀ tail : List V, tail.Nodup → (∀ v, v ∈ tail → RQ v) →
      (∀ v, v ∈ tail → used v) → ReachedCount used (tail.length + 4) := by
    intro tail hnd hrq hused
    refine ⟨x :: y :: z :: i :: tail, rfl, ?_, ?_⟩
    · refine nodupCons ?_ (nodupCons ?_ (nodupCons ?_ (nodupCons ?_ hnd)))
      · exact notMemCons (neq A hx.1 hy.1)
          (notMemCons (neq AQ hz.2.1 hx.2.1).symm
            (notMemCons (neq RSQ hi.2 hx.2.2.2).symm
              (notMemOfPred RQ hx.2.2.1 hrq)))
      · exact notMemCons (neq A hz.1 hy.1).symm
          (notMemCons (neq RSQ hi.2 hy.2.2).symm
            (notMemOfPred RQ hy.2.1 hrq))
      · exact notMemCons (neq RSQ hi.2 hz.2.2.2).symm
          (notMemOfPred RQ hz.2.2.1 hrq)
      · exact notMemOfPred RQ hi.1 hrq
    · exact allCons ux (allCons uy (allCons uz (allCons ui hused)))
  have w_nd : [w].Nodup := nodupCons List.not_mem_nil List.nodup_nil
  have w_rq : ∀ v, v ∈ [w] → RQ v := allCons hw.2.1 allNil
  have w_used : ∀ v, v ∈ [w] → used v := allCons uw allNil
  have hw_nd : ¬R (S h) → [h, w].Nodup := fun hnsh =>
    nodupCons (notMemCons (neq RS hw.2.2 hnsh).symm List.not_mem_nil) w_nd
  have hw_rq : ∀ v, v ∈ [h, w] → RQ v := allCons hh.2 w_rq
  have hw_used : ∀ v, v ∈ [h, w] → used v := allCons uh w_used
  refine ⟨extend [w] w_nd w_rq w_used, ?_, ?_⟩
  · exact fun h6 => h6.elim
      (fun hnj => extend [j, w]
        (nodupCons (notMemCons (neq R hw.1 hnj).symm List.not_mem_nil) w_nd)
        (allCons hj w_rq) (allCons uj w_used))
      (fun hnsh => extend [h, w] (hw_nd hnsh) hw_rq hw_used)
  · exact fun hnj hnsh => extend [j, h, w]
      (nodupCons (notMemCons (neq R hh.1 hnj).symm
        (notMemCons (neq R hw.1 hnj).symm List.not_mem_nil)) (hw_nd hnsh))
      (allCons hj hw_rq) (allCons uj hw_used)

end Intrinsic.Repair.Receipt
