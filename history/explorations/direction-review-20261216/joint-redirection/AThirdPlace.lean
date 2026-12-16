import ThirdReply
import OutOfReach

/-! One extra lawful division. Two rules agree everywhere in the
residue. Their first disagreement is about an amount newly formed. -/
set_option autoImplicit false
namespace Division.Return.Five
open OpenContact Replies JointDecision.Field

abbrev Sites := Option GroupOfFour.Sites
abbrev Axes := Option GroupOfFour.Axes
def a := some GroupOfFour.first
def b := some GroupOfFour.second
def m := some GroupOfFour.center
def c := some GroupOfFour.last
def d : Sites := none
def initial := branch GroupOfFour.initial GroupOfFour.center

def values (i : Sites) : ℤ :=
  if i = m then 5 else if i = b then -5 else if i = a then 2 else if i = c then -3 else 1

theorem source :
    Distributed initial values ∧ (∃ w, datum initial w = values) ∧ Hub initial m := by
  obtain ⟨grown,e,h⟩ := GroupOfFour.formed
  have good : JointDecision.Field.balanced values := by
    simp [JointDecision.Field.balanced,Fintype.sum_option,values,a,b,m,c,GroupOfFour.first,
      GroupOfFour.last,GroupOfFour.center,GroupOfFour.second,Demo.a,Demo.m,Demo.b]
  exact ⟨origin.mpr ⟨(grows grown _).formed,good⟩,
    ((readings e _).range _).mpr good,h.expands⟩

def tied := Amount.starts initial m b values
def r : State Sites Axes := ⟨tied.stock,tied.data⟩
def t := meet r a b
def u := meet t b c

theorem here : Hub r.rows b ∧ r.data b = 0 ∧ r.data a = 2 ∧
    r.data c = -3 ∧ r.data d = 1 ∧ ∀ l, l ≠ a → l ≠ c → l ≠ d → r.data l = 0 := by
  have ne : b ≠ m := by decide
  have nz : values m ≠ 0 := by decide
  have start := source.2.2
  have stop : Amount.firstTie m b values (fun _ => a) 0 := by
    rw [Amount.firstTie,Amount.seen,Finset.sum_insert (by simp [ne.symm]),Finset.sum_singleton]
    exact ⟨by decide,fun k lt => (Nat.not_lt_zero k lt).elim⟩
  have data (l : Sites) : r.data l = if l ∈ ({m,b} : Finset Sites) then 0 else values l :=
    Amount.atTie start ne nz stop l
  have hub : Hub r.rows b := by
    change Hub (Amount.starts initial m b values).stock b
    rw [Amount.first (start.forward ne) nz];exact start.moves ne
  refine ⟨hub,by rw [data];decide,by rw [data];decide,by rw [data];decide,
    by rw [data];decide,?_⟩
  intro l
  rw [data]
  rcases l with _|(_|(_|(_|⟨⟨⟩⟩))) <;> decide

theorem permits {f : ℤ → Bool} (x : f 2 = true) (y : f (-3) = false) (w : f 1 = false) :
    sole f r a ∧ oppositeAt r a c := by
  obtain ⟨_,_,va,vc,vd,other⟩ := here
  have p : sole f r a := by
    refine ⟨by omega,by rw [va,x],fun l nz ok => ?_⟩
    by_contra la
    by_cases lc : l = c
    · rw [lc,vc,y] at ok;contradiction
    by_cases ld : l = d
    · rw [ld,vd,w] at ok;contradiction
    exact nz (other l la lc ld)
  have q : oppositeAt r a c := by
    refine ⟨by rw [va,vc];decide,fun l neg => ?_⟩
    by_contra lc
    by_cases la : l = a
    · rw [la,va] at neg;omega
    by_cases ld : l = d
    · rw [ld,va,vd] at neg;omega
    exact (right_ne_zero_of_mul neg.ne) (other l la lc ld)
  exact ⟨p,q⟩

theorem follows {f : ℤ → Bool} (x : f 2 = true) (y : f (-3) = false) (w : f 1 = false) :
    round f r t ∧ round f t u ∧ New r.rows u.rows c d ∧ u.data c = -1 ∧ u.data d = 1 ∧
    (if f (-1) then round f u (meet u c d) ∧ (meet u c d).data d = 0
     else ∀ v, round f u v ↔ v = u) := by
  obtain ⟨h,z,va,vc,vd,other⟩ := here
  obtain ⟨p,q⟩ := permits x y w
  obtain ⟨first,again,eq,_⟩ := outcome h z p q
  obtain ⟨_,sum,_,_,untouched⟩ := afterBoth h z p q
  have total : r.data c + r.data a = -1 := by omega
  refine ⟨first,again,?_,sum.trans total,(untouched d (by decide) (by decide)).trans vd,?_⟩
  · rw [show u.rows = step r.rows b c from eq]
    exact (h.fresh (by decide : c ≠ b)).mpr ⟨rfl,by decide,by decide⟩
  split
  next allow =>
    have go : thirdTarget f r a c d := by
      refine ⟨by decide,by decide,by rw [total,vd];decide,by rw [total,allow],?_⟩
      intro l la lc neg
      by_contra ld
      exact right_ne_zero_of_mul neg.ne (other l la lc ld)
    obtain ⟨_,yes,_,amount⟩ := thirdUse h z p q go
    exact ⟨yes,amount.trans (by rw [vd,total];decide)⟩
  next deny =>
    intro v
    apply blocked
    intro l k hit
    have ok := ((thirdIff h z p q l k).mp hit).2.2.2.2.1
    rw [total] at ok;contradiction

/-- Same answers on the entire starting configuration, same two
rounds, same physical opening, genuinely different next event. -/
theorem sameUntilNow :
    let f := fun x : ℤ => decide (x%3 = 2)
    let g := fun x : ℤ => decide (0 < x ∧ x%3 = 2)
    (∀ l, f (values l) = g (values l)) ∧ (∀ l, f (r.data l) = g (r.data l)) ∧
    round f r t ∧ round g r t ∧ round f t u ∧ round g t u ∧
    New r.rows u.rows c d ∧ u.data d = 1 ∧
    round f u (meet u c d) ∧ (meet u c d).data d = 0 ∧
    (∀ v, round g u v ↔ v = u) := by
  intro f g
  obtain ⟨x,y,on,_,one,go⟩ := follows (f := f) (by decide) (by decide) (by decide)
  obtain ⟨x',y',_,_,_,stop⟩ := follows (f := g) (by decide) (by decide) (by decide)
  rw [if_pos (by decide)] at go
  rw [if_neg (by decide)] at stop
  refine ⟨?_,?_,x,x',y,y',on,one,go.1,go.2,stop⟩
  · rintro (_|(_|(_|(_|⟨⟨⟩⟩)))) <;> decide
  obtain ⟨_,_,va,vc,vd,other⟩ := here
  intro l
  by_cases la : l = a
  · rw [la,va];decide
  by_cases lc : l = c
  · rw [lc,vc];decide
  by_cases ld : l = d
  · rw [ld,vd];decide
  rw [other l la lc ld];decide

end Division.Return.Five
