import RoleGame

/-!
# From one response to every future deviation

The opponent uses fresh independent randomness at each date. The deviator
may condition on the entire list of past actions, with the newest first,
and even sees the true stage. Values are unnormalised discounted sums.
All stage rewards are nonnegative. An upper bound on every finite prefix
therefore controls every infinite deviation too.
-/

namespace RoleHorizon

open RoleCycle RoleOptions RoleGame Filter
open scoped Topology
noncomputable section

abbrev Past := List (Act × Act)
abbrev Strategy := Past → Stage → Mix
def Admits (f : Strategy) := ∀ w s, Legal (f w s)

def stationary (r : Stage → Mix) : Strategy := fun _ s => r s

def returns (d a : ℝ) (r : Stage → Mix) (f : Strategy) (w : Past) (s : Stage) : Nat → ℝ
  | 0 => 0
  | n+1 => avg (f w s) (fun x => avg (r (RoleCycle.flip s)) (fun y =>
      price a (income s x) + d * returns d a r f ((x,y)::w) (next s x y) n))

/-- Defend after any history. The honest infinite value is an actual limit. -/
def Defends (d a : ℝ) (r : Stage → Mix) (v : Stage → ℝ) (s : Stage) :=
  ∀ w, Tendsto (returns d a r (stationary r) w s) atTop (𝓝 (v s)) ∧
    ∀ f, Admits f → ∀ n, returns d a r f w s n ≤ v s

def Rotates (r : Stage → Mix) :=
  r (.ready true false) = turn ∧ r (.ready false true) = fund

def Sustainable (d a : ℝ) := ∃ r : Stage → Mix,
  (∀ s, Legal (r s)) ∧ Rotates r ∧ ∃ v, ∀ s, Defends d a r v s

variable {d a c t i : ℝ} {r : Stage → Mix} {v : Stage → ℝ}

private theorem upper (h : Terms d a) (law : ∀ s, Legal (r s))
    (nonneg : ∀ s, 0 ≤ v s) (opt : ∀ s, Optimal d a r v s)
    {f : Strategy} (allowed : Admits f) (w : Past) (s : Stage) (n : Nat) :
    returns d a r f w s n ≤ v s := by
  induction n generalizing w s with
  | zero => exact nonneg s
  | succ n ih =>
    rw [returns]
    refine le_trans ((allowed w s).mono (g := reply d a r v s) ?_) ?_
    · intro x
      apply (law _).mono
      exact fun y => add_le_add_right (mul_le_mul_of_nonneg_left (ih _ _) h.time) _
    · exact ((allowed w s).mono (g := fun _ => v s) (opt s).1).trans
        ((allowed w s).constant _).le

private theorem earns (h : Terms d a) (law : ∀ s, Legal (r s))
    (cap : ∀ s, v s ≤ first d) (opt : ∀ s, Optimal d a r v s)
    (w : Past) (s : Stage) (n : Nat) :
    v s ≤ returns d a r (stationary r) w s n + d^n * first d := by
  induction n generalizing w s with
  | zero => simpa [returns] using cap s
  | succ n ih =>
    rw [returns,stationary,← (law s).shift,← (opt s).2]
    apply (law s).mono
    intro x
    rw [← (law _).shift]
    apply (law _).mono
    intro y
    have l := mul_le_mul_of_nonneg_left (ih ((x,y)::w) (next s x y)) h.time
    rw [pow_succ]
    linarith

/-- One and the same rule works against all unilateral, history-dependent
changes. No restriction to a one-off decision, pure strategy or finite life. -/
theorem defends (h : Terms d a) (p : Possible d a) (z : Lottery d a c t i)
    (s : Stage) : Defends d a (play t i) (value d a c) s := by
  have bounds (a' : Stage) : 0 ≤ value d a c a' ∧ value d a c a' ≤ first d := by
    have b := h.bounds
    cases a' with
    | spent l r =>
      cases l
      · exact ⟨le_rfl,zero_le_one.trans b.2.2⟩
      · exact ⟨h.cheap,h.order.trans b.2.2⟩
    | ready l r =>
      cases l <;> cases r
      · exact ⟨z.value,z.ceiling.trans b.2.1.le⟩
      · exact ⟨b.1,b.2.1.le⟩
      · exact ⟨zero_le_one.trans b.2.2,le_rfl⟩
      · exact ⟨z.value,z.ceiling.trans b.2.1.le⟩
  have low {f : Strategy} (ok : Admits f) :=
    upper h (lawful z) (fun b => (bounds b).1) (bellman h p z) ok
  have high := earns h (lawful z) (fun b => (bounds b).2) (bellman h p z)
  intro w
  refine ⟨?_,fun f ok n => low ok w s n⟩
  have tail := (tendsto_pow_atTop_nhds_zero_of_lt_one h.time h.finite).mul_const (first d)
  have lower : Tendsto (fun n : Nat => value d a c s - d^n * first d) atTop
      (𝓝 (value d a c s)) := by
    simpa using (tendsto_const_nhds (x := value d a c s)).sub tail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (high w s n))
    (fun n => low (f := stationary (play t i)) (fun _ => lawful z) w s n)

theorem sufficient (h : Terms d a) (p : Possible d a) : Sustainable d a := by
  obtain ⟨c,t,i,z⟩ := lottery h p
  exact ⟨play t i,lawful z,⟨rfl,rfl⟩,value d a c,defends h p z⟩

theorem legalOuter : Legal outsideOnly :=
  ⟨le_rfl,zero_le_one,le_rfl,le_rfl,le_rfl,by simp [outsideOnly]⟩

theorem legalInner : Legal turn :=
  ⟨le_rfl,le_rfl,zero_le_one,le_rfl,le_rfl,by simp [turn]⟩

def alwaysOut : Strategy := fun _ _ => outsideOnly
def grabOnce : Strategy := fun w _ => if w.isEmpty then turn else outsideOnly

theorem outerIncome (h : Terms d a) (law : ∀ s, Legal (r s)) (w : Past) (l k : Bool)
    (n : Nat) : returns d a r alwaysOut w (.ready l k) n = keep d a - d^n * keep d a := by
  induction n generalizing w l k with
  | zero => simp [returns]
  | succ n ih =>
    rw [returns]
    have avgOut (f : Act → ℝ) : avg outsideOnly f = f .outer := by simp [avg,outsideOnly]
    unfold alwaysOut at *
    rw [avgOut]
    have unit (y : Act) : next (.ready l k) .outer y = .ready false (pledge y) := rfl
    simp_rw [unit,ih]
    rw [(law _).constant]
    change a + d * _ = _
    have e : keep d a * (1 - d) = a := div_mul_cancel₀ _ (sub_pos.mpr h.finite).ne'
    rw [pow_succ]
    linarith

theorem raidIncome (d a : ℝ) (law : ∀ s, Legal (r s)) (l k : Bool) :
    returns d a r grabOnce [] (.ready l k) 2 = strip d a := by
  have avgIn (f : Act → ℝ) : avg turn f = f .inner := by simp [avg,turn]
  have avgOut (f : Act → ℝ) : avg outsideOnly f = f .outer := by simp [avg,outsideOnly]
  have last (y : Act) : returns d a r grabOnce [(.inner,y)] (next (.ready l k) .inner y) 1 = a := by
    rw [returns]
    change avg outsideOnly _ = _
    rw [avgOut]
    simp only [returns,mul_zero,add_zero]
    rw [(law _).constant]
    cases y <;> rfl
  rw [returns]
  change avg turn _ = _
  rw [avgIn]
  simp_rw [last]
  rw [(law _).constant]
  rfl

/-- Lower bounds hold at either assignment, regardless of the response
after a deviation. The second deviation need never exhaust the work line. -/
theorem outsideOptions (h : Terms d a) (law : ∀ s, Legal (r s)) {l k : Bool}
    (ok : Defends d a r v (.ready l k)) :
    strip d a ≤ v (.ready l k) ∧ keep d a ≤ v (.ready l k) := by
  have legal : Admits grabOnce := by
    intro w u
    cases w
    · exact legalInner
    · exact legalOuter
  constructor
  · exact (raidIncome d a law l k).symm.le.trans ((ok []).2 grabOnce legal 2)
  · have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one h.time h.finite).mul_const (keep d a)
    have lower : Tendsto (fun n : Nat => keep d a - d^n * keep d a) atTop (𝓝 (keep d a)) := by
      simpa using (tendsto_const_nhds (x := keep d a)).sub lim
    apply le_of_tendsto lower
    exact Eventually.of_forall fun n =>
      (outerIncome h law [] l k n).symm.le.trans ((ok []).2 alwaysOut (fun _ _ => legalOuter) n)

private theorem turnCap (h : Terms d a) (u : Rotates r) (w : Past) (n : Nat) :
    returns d a r (stationary r) w (.ready true false) n ≤ first d ∧
    returns d a r (stationary r) w (.ready false true) n ≤ second d := by
  induction n generalizing w with
  | zero => exact ⟨zero_le_one.trans h.bounds.2.2,h.bounds.1⟩
  | succ n ih =>
    have earn := mul_le_mul_of_nonneg_left (ih ((.inner,.saveOuter)::w)).2 h.time
    have owe := mul_le_mul_of_nonneg_left (ih ((.saveOuter,.inner)::w)).1 h.time
    constructor
    · rw [returns]
      simp [stationary,RoleCycle.flip,u.1,u.2,turn,fund,avg,income,pocket,price,cut,pledge,
        next,WorkReserve.inside]
      linarith [h.renew]
    · rw [returns]
      simp [stationary,RoleCycle.flip,u.1,u.2,turn,fund,avg,income,pocket,price,cut,pledge,
        next,WorkReserve.inside]
      exact owe

theorem exact (h : Terms d a) : Sustainable d a ↔ Possible d a := by
  refine ⟨?_,sufficient h⟩
  rintro ⟨r,law,u,v,defend⟩
  have z := defend (.ready false true)
  have cap := le_of_tendsto (z []).1 (Eventually.of_forall fun n => (turnCap h u [] n).2)
  have o := outsideOptions h law z
  exact ⟨o.1.trans cap,o.2.trans cap⟩

#print axioms defends
#print axioms outerIncome
#print axioms raidIncome
#print axioms outsideOptions
#print axioms exact

end
end RoleHorizon
