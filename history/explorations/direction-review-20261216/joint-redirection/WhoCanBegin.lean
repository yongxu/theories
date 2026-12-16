import NoAssignment

/-! Necessity as well as sufficiency for an actual change of rows
after two rounds, without an external choice between simultaneous replies. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact Amount
variable {I K : Type} [Fintype K] {r t u : State I K} {m i j : I} {f : ℤ → Bool}

def sole (f : ℤ → Bool) (r : State I K) (i : I) :=
  r.data i ≠ 0 ∧ f (r.data i) = true ∧ ∀ k, r.data k ≠ 0 → f (r.data k) = true → k = i

def oppositeAt (r : State I K) (i j : I) :=
  r.data i * r.data j < 0 ∧ ∀ k, r.data i * r.data k < 0 → k = j

theorem inbound (h : Hub r.rows m) (z : r.data m = 0) :
    agrees f r i j ↔ j = m ∧ sole f r i := by
  rw [single h,intoEmpty h z]
  constructor
  · rintro ⟨⟨e,nz,ok⟩,only⟩
    exact ⟨e,nz,ok,fun k a b => (only k m ((intoEmpty h z).mpr ⟨rfl,a,b⟩)).1⟩
  · rintro ⟨rfl,nz,ok,only⟩
    refine ⟨⟨rfl,nz,ok⟩,fun a b q => ?_⟩
    obtain ⟨e,x,y⟩ := (intoEmpty h z).mp q
    exact ⟨only a x y,e⟩

variable [DecidableEq I]

theorem landedHere (h : Hub r.rows m) (z : r.data m = 0) (p : sole f r i) :
    let a := meet r i m
    a.rows = r.rows ∧ a.data m = r.data i ∧
      ∀ k, r.data i * a.data k < 0 ↔ r.data i * r.data k < 0 := by
  have im : i ≠ m := fun e => p.1 (e ▸ z)
  have on := (h.forward im).reverse
  have ok := (admissible h r.data _ _).mpr ⟨p.1,on⟩
  have e := fire h ok
  refine ⟨by rw [e.1];exact still on (h.unit _ im),?_,?_⟩
  · rw [e.1]
    exact (passes_unit _ on.1 on.2.1).2.trans (by rw [z,zero_add])
  intro k
  by_cases ki : k = i
  · subst k
    simp [e.2.2.1,not_lt.mpr (mul_self_nonneg (r.data i))]
  by_cases km : k = m
  · subst k
    have empty : (meet r i m).data m = r.data i := by
      rw [e.1]
      exact (passes_unit _ on.1 on.2.1).2.trans (by rw [z,zero_add])
    simp [empty,z,not_lt.mpr (mul_self_nonneg (r.data i))]
  rw [(OpenContact.untouched h ok ki km).2]

theorem outbound (h : Hub r.rows m) (z : r.data m = 0) (p : sole f r i) {a b : I} :
    agrees f (meet r i m) a b ↔ a = m ∧ oppositeAt r i b := by
  obtain ⟨eq,d,who⟩ := landedHere h z p
  have now : Hub (meet r i m).rows m := by rw [eq];exact h
  have live : (meet r i m).data m ≠ 0 := d.trans_ne p.1
  have ask (x y : I) : asks f (meet r i m) x y ↔ x = m ∧ r.data i * r.data y < 0 := by
    rw [fromFull now live,d,who y,and_iff_left p.2.1]
  rw [single now,ask]
  constructor
  · rintro ⟨⟨e,q⟩,only⟩
    exact ⟨e,q,fun k n => (only m k ((ask m k).mpr ⟨rfl,n⟩)).2⟩
  · rintro ⟨rfl,n,only⟩
    refine ⟨⟨rfl,n⟩,fun c k q => ?_⟩
    obtain ⟨e,neg⟩ := (ask c k).mp q
    exact ⟨e,only k neg⟩

theorem outcome (h : Hub r.rows m) (z : r.data m = 0)
    (p : sole f r i) (q : oppositeAt r i j) :
    let a := meet r i m
    let b := meet a m j
    round f r a ∧ round f a b ∧ b.rows = step r.rows m j ∧
      b.rows ≠ r.rows ∧ New r.rows b.rows j i := by
  let a := meet r i m
  have im : i ≠ m := fun e => p.1 (e ▸ z)
  have jm : j ≠ m := by
    rintro rfl
    have e := q.1
    rw [z,mul_zero] at e
    exact (lt_irrefl _ e)
  have ij : i ≠ j := by rintro rfl;exact (mul_self_nonneg _).not_gt q.1
  have x := (inbound h z).mpr (show m = m ∧ sole f r i from ⟨rfl,p⟩)
  have y : agrees f a m j := (outbound h z p).mpr ⟨rfl,q⟩
  have eq : a.rows = r.rows := (landedHere h z p).1
  have now : Hub a.rows m := by rw [eq];exact h
  have rows : (meet a m j).rows = step r.rows m j := by
    rw [(fire now y.1.2.1).1,eq]
  refine ⟨(matched h x).mpr rfl,(matched now y).mpr rfl,rows,?_,?_⟩
  · rw [rows];exact (h.changes (h.forward jm)).mpr rfl
  · rw [rows];exact (h.fresh jm).mpr ⟨rfl,ij,im⟩

end Division.Return.Replies
