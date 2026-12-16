import RoleSamples

/-!
# More evidence versus a shorter personal future

Each preparation takes one slot. At every slot an incumbent remains with
conditional probability s, independently of the site and the reports.
The next decision date is n slots away. If replaced, the former holder
receives no further income. New occupants inherit the actual records.
Occupancy is supplied. No births or guarantee of staffing follow from
the four-neighbour dynamics.
-/

namespace RoleLifetime

open RoleCycle RoleOptions RoleGame RoleHorizon RoleRisk RoleChannel RoleChance RoleSamples
noncomputable section

/-- Keep the two outcomes separate until after the survival calculation. -/
def after (s next gone : ℝ) : Nat → ℝ
  | 0 => next
  | n+1 => s * after s next gone n + (1-s)*gone

theorem survival (s next gone : ℝ) (n : Nat) :
    after s next gone n = s^n*next + (1-s^n)*gone := by
  induction n with
  | zero => ring_nf; rfl
  | succ n ih => rw [after,ih,pow_succ]; ring

def personal (s a : ℝ) (slots : Nat) (r : Stage → Mix)
    (f : Strategy) (w : Past) (z : Stage) : Nat → ℝ
  | 0 => 0
  | n+1 => avg (f w z) (fun x => avg (r (RoleCycle.flip z)) (fun y =>
      price a (income z x) + after s
        (personal s a slots r f ((x,y)::w) (next z x y) n) 0 slots))

/-- The weight is derived from how long the present person can still
receive something. No extra time preference is applied. -/
theorem sameReturn (s a : ℝ) (slots : Nat) (r : Stage → Mix)
    (f : Strategy) (w : Past) (z : Stage) (n : Nat) :
    personal s a slots r f w z n = returns (s^slots) a r f w z n := by
  induction n generalizing w z with
  | zero => rfl
  | succ n ih =>
    rw [personal,returns]
    simp_rw [ih,survival,mul_zero,add_zero]

/-- A 25% risk of replacement over two slots. -/
def stay := Real.sqrt (3/4)

theorem square : stay ^ 2 = 3/4 := Real.sq_sqrt (by norm_num)

theorem range : 86/100 < stay ∧ stay < 86603/100000 := by
  have pos : 0 ≤ stay := Real.sqrt_nonneg _
  constructor <;> nlinarith [square]

theorem long : Region stay (4/21) := by
  have b := range
  have z : first stay = 4 := by rw [first,← sq,square]; norm_num
  have k : 0 < 1 - stay := by linarith [b.2]
  constructor
  · constructor <;> linarith [b.1,b.2]
  · norm_num
  · unfold Interior second strip keep
    rw [z,div_lt_iff₀ k]
    constructor <;> nlinarith [square,b.1]

/-- With only one preparation both overlap constraints would be tight.
The two required equalities for that putative fair coin conflict. -/
theorem tooLittle (k : Channel) (bad : 1/2 ≤ overlap k) : ¬ usable k stay (4/21) := by
  obtain ⟨c,t,i,z⟩ := lottery long.toTerms ⟨long.strict.1.le,long.strict.2.le⟩
  intro ok
  obtain ⟨e,f⟩ := (RoleChannel.criterion long z _ _).mp ok
  change overlap k ≤ t at e
  change overlap k ≤ i at f
  have ti : t = 1/2 := by linarith [z.sum]
  have ii : i = 1/2 := by linarith [z.sum]
  have l := z.takes
  have r := z.invests
  have w : first stay = 4 := by rw [first,← sq,square]; norm_num
  rw [ti,ii,againstInner,w,strip] at l
  rw [ti,againstSave,second,w] at r
  have eq : c = 5/2 + (2/21)*stay := by linarith
  rw [eq] at r
  nlinarith [square,range.1]

/-- Even a perfect report arrives too late when n ≥ 3. The small
separation at n = 3 is strict in exact arithmetic. -/
theorem tooLate (n : Nat) (longer : 3 ≤ n) :
    ¬ Sustainable (stay^n) (4/21) := by
  have s₀ : 0 ≤ stay := Real.sqrt_nonneg _
  have s₁ : stay < 1 := by linarith [range.2]
  have d₀ := pow_nonneg s₀ n
  let cap : ℝ := (3/4)*(86603/100000)
  have m : stay^n ≤ cap := by
    refine (pow_le_pow_of_le_one s₀ s₁.le longer).trans ?_
    rw [show (3:Nat) = 2+1 by rfl,pow_succ,square]
    exact mul_le_mul_of_nonneg_left range.2.le (by norm_num)
  have terms : Terms (stay^n) (4/21) :=
    ⟨d₀,m.trans_lt (by unfold cap; norm_num),by norm_num,by norm_num⟩
  intro ok
  have bad := ((frontier terms).mp ((RoleHorizon.exact terms).mp ok)).1
  have less : 0 ≤ (cap-stay^n) *
      (1-4/21+cap+stay^n+(4/21)*(cap*cap+cap*stay^n+stay^n*stay^n)) := by
    have v : 0 ≤ cap := d₀.trans m
    have t : 0 ≤ (1:ℝ)-4/21 := by norm_num
    exact mul_nonneg (sub_nonneg.mpr m)
      (add_nonneg (add_nonneg (add_nonneg t v) d₀) (by positivity))
  have edge : cap < (1+cap*(4/21))*(1-cap*cap) := by unfold cap; norm_num
  linarith only [bad,less,edge]

/-- A fixed positive number of independent preparations is used on every
round. Only two can sustain this full-rate rotation for the specified terms. -/
theorem exactlyTwo (k : Channel) (e : overlap k = 1/2) (n : Nat) (pos : 0 < n) :
    usable (samples k n) (stay^n) (4/21) ↔ n = 2 := by
  constructor
  · intro ok
    by_cases h : 3 ≤ n
    · obtain ⟨r,v,a,_⟩ := ok
      exact False.elim (tooLate _ h ⟨r,a.1,a.2.1,v,a.2.2⟩)
    by_cases g : n = 1
    · subst n
      rw [pow_one] at ok
      exact False.elim (tooLittle _ (by rw [product,e,pow_one]) ok)
    omega
  · rintro rfl
    rw [square,threshold,e]
    norm_num

theorem spin (n : Nat) (pos : 0 < n) :
    usable (samples fresh n) (stay^n) (4/21) ↔ n = 2 :=
  exactlyTwo fresh once n pos

#print axioms survival
#print axioms sameReturn
#print axioms tooLittle
#print axioms tooLate
#print axioms exactlyTwo
#print axioms spin

end
end RoleLifetime
