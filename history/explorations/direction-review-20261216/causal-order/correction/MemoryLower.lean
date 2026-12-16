import Init

set_option autoImplicit false

/-!
Memory separation lower bounds forced by acceptance/rejection of the same
proposal and acceptance/rejection after common continuations.
-/

namespace Intrinsic.Repair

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

theorem four_words (A R : V → Prop) (S : V → V) (x y i k : V)
    (hx : A x ∧ ¬R x ∧ ¬R (S x))
    (hy : ¬A y ∧ ¬R y ∧ ¬R (S y))
    (hi : ¬R i ∧ R (S i)) (hk : R k) :
    [x, y, i, k].Nodup := by
  let RS : V → Prop := fun v => R (S v)
  refine nodupCons ?_ (nodupCons ?_ (nodupCons ?_ (nodupCons List.not_mem_nil List.nodup_nil)))
  · exact notMemCons (neq A hx.1 hy.1)
      (notMemCons (neq RS hi.2 hx.2.2).symm
        (notMemCons (neq R hk hx.2.1).symm List.not_mem_nil))
  · exact notMemCons (neq RS hi.2 hy.2.2).symm
      (notMemCons (neq R hk hy.2.1).symm List.not_mem_nil)
  · exact notMemCons (neq R hk hi.1).symm List.not_mem_nil

theorem seven_words (A R : V → Prop) (Q S : V → V) (x y z j i k w : V)
    (hx : ¬R x ∧ ¬R (Q x) ∧ ¬R (S (Q x)) ∧ A x ∧ ¬ A (Q x))
    (hy : ¬R y ∧ ¬R (Q y) ∧ ¬R (S (Q y)) ∧ ¬A y)
    (hz : ¬R z ∧ ¬R (Q z) ∧ ¬R (S (Q z)) ∧ A z ∧ A (Q z))
    (hj : ¬R j ∧ R (Q j)) (hi : ¬R i ∧ ¬R (Q i) ∧ R (S (Q i)))
    (hk : R k ∧ ¬R (S k)) (hw : R w ∧ R (S w)) :
    [x, y, z, j, i, k, w].Nodup := by
  let AQ : V → Prop := fun v => A (Q v)
  let RQ : V → Prop := fun v => R (Q v)
  let RS : V → Prop := fun v => R (S v)
  let RSQ : V → Prop := fun v => R (S (Q v))
  refine nodupCons ?_ (nodupCons ?_ (nodupCons ?_ (nodupCons ?_
    (nodupCons ?_ (nodupCons ?_ (nodupCons List.not_mem_nil List.nodup_nil))))))
  · exact notMemCons (neq A hx.2.2.2.1 hy.2.2.2)
      (notMemCons (neq AQ hz.2.2.2.2 hx.2.2.2.2).symm
        (notMemCons (neq RQ hj.2 hx.2.1).symm
          (notMemCons (neq RSQ hi.2.2 hx.2.2.1).symm
            (notMemCons (neq R hk.1 hx.1).symm
              (notMemCons (neq R hw.1 hx.1).symm List.not_mem_nil)))))
  · exact notMemCons (neq A hz.2.2.2.1 hy.2.2.2).symm
      (notMemCons (neq RQ hj.2 hy.2.1).symm
        (notMemCons (neq RSQ hi.2.2 hy.2.2.1).symm
          (notMemCons (neq R hk.1 hy.1).symm
            (notMemCons (neq R hw.1 hy.1).symm List.not_mem_nil))))
  · exact notMemCons (neq RQ hj.2 hz.2.1).symm
      (notMemCons (neq RSQ hi.2.2 hz.2.2.1).symm
        (notMemCons (neq R hk.1 hz.1).symm
          (notMemCons (neq R hw.1 hz.1).symm List.not_mem_nil)))
  · exact notMemCons (neq RQ hj.2 hi.2.1)
      (notMemCons (neq R hk.1 hj.1).symm
        (notMemCons (neq R hw.1 hj.1).symm List.not_mem_nil))
  · exact notMemCons (neq R hk.1 hi.1).symm
      (notMemCons (neq R hw.1 hi.1).symm List.not_mem_nil)
  · exact notMemCons (neq RS hw.2 hk.2).symm List.not_mem_nil

end Intrinsic.Repair
