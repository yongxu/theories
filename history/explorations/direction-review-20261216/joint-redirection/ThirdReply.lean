import AloneAtTheCenter
import TwoRepliesHere

/-! Compute the state on which a third action would have to act.
In particular, a graph opening by itself does not supply an amount. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact
variable {I K : Type} [Fintype K] [DecidableEq I]
    {r : State I K} {m i j : I} {f : ℤ → Bool}

def second (r : State I K) (m i j : I) := meet (meet r i m) m j

theorem afterBoth (h : Hub r.rows m) (z : r.data m = 0)
    (p : sole f r i) (q : oppositeAt r i j) :
    let u := second r m i j
    Hub u.rows j ∧ u.data j = r.data j + r.data i ∧
      u.data i = 0 ∧ u.data m = 0 ∧
      ∀ k, k ≠ j → k ≠ i → u.data k = r.data k := by
  let t := meet r i m
  have ij : i ≠ j := by rintro rfl;exact (mul_self_nonneg _).not_gt q.1
  have jm : j ≠ m := fun e => right_ne_zero_of_mul q.1.ne (e ▸ z)
  have im : i ≠ m := fun e => p.1 (e ▸ z)
  have inOn : OpenContact.effective r i m :=
    ((inbound h z).mpr (show m = m ∧ sole f r i from ⟨rfl,p⟩)).1.2.1
  obtain ⟨_,prev,clear,_⟩ := fire h inOn
  have outOn : OpenContact.effective t m j :=
    ((outbound h z p).mpr (show m = m ∧ oppositeAt r i j from ⟨rfl,q⟩)).1.2.1
  obtain ⟨eq,now,old,_⟩ := fire prev outOn
  have on := prev.forward jm
  have same := (OpenContact.untouched h inOn ij.symm jm).2
  refine ⟨now,?_,(OpenContact.untouched prev outOn im ij).2.trans clear,old,?_⟩
  · rw [second,eq]
    exact (passes_unit t.data on.1 on.2.1).2.trans (by
      change (meet r i m).data j + (meet r i m).data m = _
      rw [same,(landedHere h z p).2.1])
  intro k kj ki
  by_cases km : k = m
  · subst k;exact old.trans z.symm
  exact (OpenContact.untouched prev outOn km kj).2.trans (OpenContact.untouched h inOn ki km).2

def thirdTarget (f : ℤ → Bool) (r : State I K) (i j k : I) :=
  let d := r.data j + r.data i
  k ≠ i ∧ k ≠ j ∧ d * r.data k < 0 ∧ f d = true ∧
    ∀ l, l ≠ i → l ≠ j → d * r.data l < 0 → l = k

theorem thirdIff (h : Hub r.rows m) (z : r.data m = 0)
    (p : sole f r i) (q : oppositeAt r i j) (a k : I) :
    agrees f (second r m i j) a k ↔ a = j ∧ thirdTarget f r i j k := by
  let u := second r m i j
  let d := r.data j + r.data i
  obtain ⟨now,amount,zero,_,away⟩ := afterBoth h z p q
  by_cases eq : d = 0
  · have gone : u.data j = 0 := amount.trans eq
    refine iff_of_false (fun e => ?_) (fun e => ?_)
    · obtain ⟨_,nz,ok,_⟩ := (inbound now gone).mp e
      have aj : a ≠ j := fun x => nz ((congrArg u.data x).trans gone)
      have ai : a ≠ i := fun x => nz (x ▸ zero)
      rw [away a aj ai] at nz ok
      exact ai (p.2.2 a nz ok)
    · exact (lt_irrefl (0 : ℤ)) (by
        have neg : d * r.data k < 0 := e.2.2.2.1
        rwa [eq,zero_mul] at neg)
  have active : u.data j ≠ 0 := amount.trans_ne eq
  have want (x y : I) : asks f u x y ↔ x = j ∧ y ≠ i ∧ y ≠ j ∧ d * r.data y < 0 ∧ f d = true := by
    rw [fromFull now active]
    by_cases yi : y = i
    · subst y;simp [zero]
    by_cases yj : y = j
    · subst y;simp [not_lt.mpr (mul_self_nonneg ((second r m i j).data j))]
    rw [amount,away y yj yi,and_iff_right yi,and_iff_right yj]
  rw [single now,want]
  constructor
  · rintro ⟨⟨e,ki,kj,neg,ok⟩,only⟩
    exact ⟨e,ki,kj,neg,ok,fun l li lj hi =>
      (only j l ((want j l).mpr ⟨rfl,li,lj,hi,ok⟩)).2⟩
  · rintro ⟨rfl,ki,kj,neg,ok,only⟩
    refine ⟨⟨rfl,ki,kj,neg,ok⟩,fun x l e => ?_⟩
    obtain ⟨e,li,lj,hi,_⟩ := (want x l).mp e
    exact ⟨e,only l li lj hi⟩

end Division.Return.Replies

/-! A third exchange over a link which was actually absent at the
start. The two uniqueness requirements also limit what remains. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact
variable {I K : Type} [Fintype K] [DecidableEq I]
    {r : State I K} {m i j k : I} {f : ℤ → Bool}

theorem thirdUse (h : Hub r.rows m) (z : r.data m = 0)
    (p : sole f r i) (q : oppositeAt r i j) (go : thirdTarget f r i j k) :
    let u := second r m i j
    let v := meet u j k
    New r.rows u.rows j k ∧ round f u v ∧ v.data k ≠ u.data k ∧
      v.data k = r.data k + (r.data j + r.data i) := by
  intro u v
  obtain ⟨now,amount,_,_,away⟩ := afterBoth h z p q
  have edge := now.forward go.2.1
  have jm : j ≠ m := fun e => right_ne_zero_of_mul q.1.ne (e ▸ z)
  have km : k ≠ m := fun e => right_ne_zero_of_mul go.2.2.1.ne (e ▸ z)
  have ok : agrees f u j k := (thirdIff h z p q j k).mpr ⟨rfl,go⟩
  have eq : v.data k = u.data k + u.data j := by
    rw [show v = _ from (fire now ok.1.2.1).1]
    exact (passes_unit u.data edge.1 edge.2.1).2
  refine ⟨?_,(matched now ok).mpr rfl,?_,?_⟩
  · have link : u.rows = step r.rows m j := (outcome h z p q).2.2.1
    rw [link];exact (h.fresh jm).mpr ⟨rfl,go.2.1,km⟩
  · rw [eq,amount]
    exact fun e => (left_ne_zero_of_mul go.2.2.1.ne) (add_left_cancel (e.trans (add_zero _).symm))
  · exact eq.trans (congrArg₂ (· + ·) (away k go.2.1 go.1) amount)

private theorem signs {x y z w : ℤ}
    (nx : x ≠ 0) (xz : 0 ≤ x*z) (yz : y*z < 0)
    (xw : 0 ≤ x*w) (yw : 0 ≤ y*w) : w = 0 := by
  rcases mul_neg_iff.mp yz with a|a <;>
    rcases mul_nonneg_iff.mp xz with b|b <;>
    rcases mul_nonneg_iff.mp xw with c|c <;>
    rcases mul_nonneg_iff.mp yw with e|e <;> omega

omit [Fintype K] [DecidableEq I] in
theorem exhausted (p : sole f r i) (q : oppositeAt r i j) (go : thirdTarget f r i j k)
    {l : I} (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) : r.data l = 0 :=
  signs p.1 (le_of_not_gt fun e => go.2.1 (q.2 k e)) go.2.2.1
    (le_of_not_gt fun e => lj (q.2 l e))
    (le_of_not_gt fun e => lk (go.2.2.2.2 l li lj e))

theorem afterThird (h : Hub r.rows m) (z : r.data m = 0)
    (p : sole f r i) (q : oppositeAt r i j) (go : thirdTarget f r i j k) :
    let v := meet (second r m i j) j k
    (∀ l, l ≠ k → v.data l = 0) ∧ ∀ t, round f v t ↔ t = v := by
  intro v
  obtain ⟨now,_,zero,_,away⟩ := afterBoth h z p q
  have ok := (thirdIff h z p q j k).mpr ⟨rfl,go⟩
  obtain ⟨_,next,cleared,_⟩ := fire now ok.1.2.1
  have left (l : I) (lk : l ≠ k) : v.data l = 0 := by
    by_cases lj : l = j
    · subst l;exact cleared
    have eq : v.data l = _ := (OpenContact.untouched now ok.1.2.1 lj lk).2
    by_cases li : l = i
    · subst l;exact eq.trans zero
    exact eq.trans ((away l lj li).trans (exhausted p q go li lj lk))
  refine ⟨left,fun _ => blocked ?_⟩
  intro a b on
  by_cases quiet : v.data k = 0
  · have nz := ((intoEmpty next quiet).mp on.1).2.1
    by_cases ak : a = k
    · subst a;exact nz quiet
    exact nz (left a ak)
  have neg := ((fromFull next quiet).mp on.1).2.1
  by_cases bk : b = k
  · subst b;exact (mul_self_nonneg _).not_gt neg
  rw [show (meet (second r m i j) j k).data b = 0 from left b bk,mul_zero] at neg
  exact (lt_irrefl _ neg)

end Division.Return.Replies

/-! On a balanced star, characterize every common test that actually
uses a newly created contact on the next round. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact Finset
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
    {r : State I K} {m i j k : I} {f : ℤ → Bool}

def three (f : ℤ → Bool) (r : State I K) (m i j k : I) :=
  agrees f r i m ∧ agrees f (meet r i m) m j ∧ agrees f (second r m i j) j k

theorem threeIff (h : Hub r.rows m) (z : r.data m = 0)
    (total : JointDecision.Field.balanced r.data) :
    three f r m i j k ↔
      r.data i * r.data j < 0 ∧ 0 < r.data i * r.data k ∧
      r.data j + r.data i = -r.data k ∧
      (∀ l, l ≠ i → l ≠ j → l ≠ k → r.data l = 0) ∧
      f (r.data i) = true ∧ f (r.data j) = false ∧
      f (r.data k) = false ∧ f (-r.data k) = true := by
  unfold three
  rw [inbound h z, and_iff_right rfl]
  constructor
  · rintro ⟨p,a,b⟩
    have q := ((outbound h z p).mp a).2
    have go := ((thirdIff h z p q j k).mp b).2
    have ij : i ≠ j := by rintro rfl;exact (mul_self_nonneg _).not_gt q.1
    have nk := right_ne_zero_of_mul go.2.2.1.ne
    have off (l : I) (li : l ≠ i) (nz : r.data l ≠ 0) : f (r.data l) = false :=
      Bool.eq_false_iff.mpr fun e => li (p.2.2 l nz e)
    have pos : 0 < r.data i * r.data k :=
      lt_of_le_of_ne (le_of_not_gt fun e => go.2.1 (q.2 k e)) (mul_ne_zero p.1 nk).symm
    have eq : r.data j + r.data i = -r.data k := by
      let u := second r m i j
      let v := meet u j k
      obtain ⟨_,first⟩ := OpenContact.preserved h i m
      have endZero : ∑ l, v.data l = 0 :=
        (sumFixed (afterBoth h z p q).1 j k).trans
          ((sumFixed first m j).trans ((sumFixed h i m).trans total))
      have left := (afterThird h z p q go).1
      rw [sum_eq_single k (fun l _ lk => left l lk) (by simp)] at endZero
      have sum : v.data k = _ := (thirdUse h z p q go).2.2.2
      have zero : r.data k + (r.data j + r.data i) = 0 := sum.symm.trans endZero
      omega
    exact ⟨q.1,pos,eq,fun _ => exhausted p q go,p.2.1,
      off j ij.symm (right_ne_zero_of_mul q.1.ne),off k go.1 nk,eq ▸ go.2.2.2.1⟩
  · rintro ⟨neg,pos,eq,other,yes,no,off,ok⟩
    have ki : k ≠ i := by rintro rfl;rw [yes] at off;contradiction
    have kj : k ≠ j := by rintro rfl;omega
    have p : sole f r i := by
      refine ⟨left_ne_zero_of_mul neg.ne,yes,fun l live take => ?_⟩
      by_contra li
      by_cases lj : l = j
      · rw [lj,no] at take;contradiction
      by_cases lk : l = k
      · rw [lk,off] at take;contradiction
      exact live (other l li lj lk)
    have q : oppositeAt r i j := by
      refine ⟨neg,fun l hit => ?_⟩
      by_contra lj
      by_cases li : l = i
      · rw [li] at hit;exact (mul_self_nonneg _).not_gt hit
      by_cases lk : l = k
      · rw [lk] at hit;omega
      exact right_ne_zero_of_mul hit.ne (other l li lj lk)
    refine ⟨p,(outbound h z p).mpr ⟨rfl,q⟩,(thirdIff h z p q _ _).mpr
      ⟨rfl,ki,kj,?_,by rw [eq];exact ok,?_⟩⟩
    · rw [eq,neg_mul,neg_lt_zero]
      exact mul_self_pos.mpr (right_ne_zero_of_mul pos.ne')
    intro l li lj hit
    by_contra lk
    exact right_ne_zero_of_mul hit.ne (other l li lj lk)

end Division.Return.Replies
