import RoleHorizon

/-!
# What must a new reader be able to tell apart?

The readout here is an arbitrary deterministic encoding of the two
relative bits when work is available. Work status itself remains readable.
Within the strict region, and for a positive value of the outer light,
the exact three-way distinction is necessary for *any* common stationary
rule defending the rotation and sufficient to implement one.
-/

namespace RoleReading

open RoleCycle RoleOptions RoleGame RoleHorizon Filter
open scoped Topology
noncomputable section

variable {d a : ℝ} {r : Stage → Mix} {v : Stage → ℝ}

def Checks (d a : ℝ) (r : Stage → Mix) (v : Stage → ℝ) :=
  (∀ s, Legal (r s)) ∧ Rotates r ∧ ∀ s, Defends d a r v s

def choose : Act → Mix
  | .rest => ⟨1,0,0,0,0⟩
  | .outer => outsideOnly
  | .inner => turn
  | .saveOuter => fund
  | .saveInner => ⟨0,0,0,0,1⟩

theorem chooses (x : Act) (f : Act → ℝ) : avg (choose x) f = f x := by
  cases x <;> simp [avg,choose,turn,outsideOnly,fund]

theorem legalPick (x : Act) : Legal (choose x) := by
  cases x <;> constructor <;> simp [choose,turn,outsideOnly,fund]

private def oneMove (r : Stage → Mix) (x : Act) : Strategy :=
  fun w s => if w.isEmpty then choose x else r s

private theorem resume (d a : ℝ) (r : Stage → Mix) (x : Act) (w : Past)
    (u : Act × Act) (s : Stage) (n : Nat) :
    returns d a r (oneMove r x) (u::w) s n = returns d a r (stationary r) (u::w) s n := by
  induction n generalizing w u s with
  | zero => rfl
  | succ n ih =>
    rw [returns,returns]
    simp_rw [ih]
    rfl

private theorem meanLimit {f : Nat → Act → ℝ} {g : Act → ℝ}
    (p : Mix) (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => avg p (f n)) atTop (𝓝 (avg p g)) :=
  (((((h .rest).const_mul _).add ((h .outer).const_mul _)).add
    ((h .inner).const_mul _)).add ((h .saveOuter).const_mul _)).add ((h .saveInner).const_mul _)

/-- Necessary optimality, derived from full-history protection. -/
theorem optimal (check : Checks d a r v) (s : Stage) : Optimal d a r v s := by
  let q (n : Nat) (x : Act) := avg (r (RoleCycle.flip s)) (fun y =>
    price a (income s x) + d * returns d a r (stationary r) [(x,y)] (next s x y) n)
  have lim (x : Act) : Tendsto (fun n => q n x) atTop (𝓝 (reply d a r v s x)) :=
    meanLimit (f := fun n y =>
      price a (income s x) + d * returns d a r (stationary r) [(x,y)] (next s x y) n)
      _ (fun y => tendsto_const_nhds.add
        (((check.2.2 _ [(x,y)]).1).const_mul d))
  constructor
  · intro x
    have ok : Admits (oneMove r x) := by
      intro w u
      cases w
      · exact legalPick x
      · exact check.1 u
    apply le_of_tendsto (lim x)
    apply Eventually.of_forall
    intro n
    have e := (check.2.2 s []).2 _ ok (n+1)
    rw [returns] at e
    change avg (choose x) _ ≤ _ at e
    rw [chooses] at e
    simp_rw [resume] at e
    exact e
  · have l := ((check.2.2 s []).1).comp (tendsto_add_atTop_nat 1)
    have step : Tendsto (fun n => avg (r s) (q n)) atTop (𝓝 (v s)) := by
      apply l.congr'
      exact Eventually.of_forall fun n => rfl
    exact tendsto_nhds_unique (meanLimit (r s) lim) step

theorem rotationValue (h : Terms d a) (check : Checks d a r v) :
    v (.ready true false) = first d ∧ v (.ready false true) = second d := by
  have L := (optimal check (.ready true false)).2
  have R := (optimal check (.ready false true)).2
  obtain ⟨i,p⟩ := check.2.1
  simp [reply,avg,RoleCycle.flip,i,p,turn,fund,price,income,pocket,cut,pledge,
    next,WorkReserve.inside] at L R
  have main : v (.ready true false) = first d := by
    rw [first,eq_div_iff h.den.ne']
    have := congrArg (d * ·) R
    linarith
  exact ⟨main,by rw [← R,main]; rfl⟩

theorem residual (h : Terms d a) (law : ∀ s, Legal (r s))
    (w : Past) (l k : Bool) (n : Nat) :
    returns d a r (stationary r) w (.spent l k) n ≤ if l then a else 0 := by
  induction n generalizing w l k with
  | zero =>
    cases l
    · exact le_rfl
    · exact h.cheap
  | succ n ih =>
    have up {p : Mix} {f : Act → ℝ} {b : ℝ} (lawful : Legal p) (e : ∀ x, f x ≤ b) :
        avg p f ≤ b :=
      (lawful.mono (g := fun _ => b) e).trans (lawful.constant _).le
    rw [returns,stationary]
    apply up (law _)
    intro x
    apply up (law _)
    intro y
    have e := mul_le_mul_of_nonneg_left
      (ih ((x,y)::w) (l && !WorkReserve.outside (cut x)) (k && !WorkReserve.outside (cut y))) h.time
    refine le_trans (add_le_add_right e _) ?_
    have b := mul_le_of_le_one_left h.cheap h.finite.le
    cases x <;> cases l <;>
      simp [income,price,pocket,cut,pledge,WorkReserve.outside] <;> linarith [h.cheap]

theorem equalTurn (h : Terms d a) (check : Checks d a r v)
    (strict : strip d a < second d) (b : Bool) : r (.ready b b) ≠ turn := by
  intro same
  have cap : v (.spent true true) ≤ a :=
    le_of_tendsto (check.2.2 _ []).1
      (Eventually.of_forall fun n => residual h check.1 [] true true n)
  have earns := (optimal check (.ready b b)).2
  have refuse := (optimal check (.ready b b)).1 .saveOuter
  have swap : RoleCycle.flip (.ready b b) = .ready b b := rfl
  simp [reply,avg,swap,same,turn,price,income,pocket,cut,pledge,next,WorkReserve.inside]
    at earns refuse
  rw [(rotationValue h check).1] at refuse
  unfold strip second at strict
  linarith [mul_le_mul_of_nonneg_left cap h.time]

theorem equalFund (h : Terms d a) (check : Checks d a r v)
    (aPos : 0 < a) (b : Bool) : r (.ready b b) ≠ fund := by
  intro same
  have earns := (optimal check (.ready b b)).2
  have grab := (optimal check (.ready b b)).1 .inner
  have swap : RoleCycle.flip (.ready b b) = .ready b b := rfl
  simp [reply,avg,swap,same,fund,price,income,pocket,cut,pledge,next,WorkReserve.inside]
    at earns grab
  obtain ⟨firstV,secondV⟩ := rotationValue h check
  rw [secondV] at grab
  have bound : first d ≤ v (.ready b b) := by linarith [h.renew]
  cases b
  · have keep := (optimal check (.ready false true)).1 .outer
    simp [reply,avg,RoleCycle.flip,check.2.1.1,turn,price,income,pocket,cut,pledge,next,
      WorkReserve.inside,secondV] at keep
    have y := mul_le_mul_of_nonneg_left bound h.time
    unfold second at *
    linarith
  · have pos : 0 < v (.ready true true) := by linarith [h.bounds.2.2]
    exact (ne_of_lt (mul_lt_of_lt_one_left pos h.finite)) earns

inductive Read where
  | both | collect | contribute

def meaning : Bool → Bool → Read
  | false, false => .both
  | true, true => .both
  | true, false => .collect
  | false, true => .contribute

def Separates {Y : Type} (code : Bool → Bool → Y) :=
  ∀ l k u z, code l k = code u z → meaning l k = meaning u z

def Implements {Y : Type} (d a : ℝ) (code : Bool → Bool → Y) :=
  ∃ r v, Checks d a r v ∧ ∃ decoder : Y → Mix,
    ∀ l k, decoder (code l k) = r (.ready l k)

theorem sufficient {Y : Type} (h : Terms d a) (p : Possible d a)
    {code : Bool → Bool → Y} (good : Separates code) : Implements d a code := by
  classical
  obtain ⟨c,t,i,u⟩ := lottery h p
  let f (y : Y) := if y = code true false then turn
    else if y = code false true then fund else openMix t i
  have id (l k : Bool) : f (code l k) = play t i (.ready l k) := by
    unfold f
    cases l <;> cases k
    · rw [if_neg (fun e => Read.noConfusion (good _ _ _ _ e)),
        if_neg (fun e => Read.noConfusion (good _ _ _ _ e))]
      rfl
    · rw [if_neg (fun e => Read.noConfusion (good _ _ _ _ e)),if_pos rfl]
      rfl
    · rw [if_pos rfl]
      rfl
    · rw [if_neg (fun e => Read.noConfusion (good _ _ _ _ e)),
        if_neg (fun e => Read.noConfusion (good _ _ _ _ e))]
      rfl
  exact ⟨play t i,value d a c,⟨lawful u,⟨rfl,rfl⟩,defends h p u⟩,f,id⟩

/-- A three-way readout is least sufficient. The two equal states may
be merged, although neither may be merged with an assigned role. -/
theorem criterion {Y : Type} (h : Terms d a) (aPos : 0 < a) (p : Possible d a)
    (strict : strip d a < second d) (code : Bool → Bool → Y) :
    Implements d a code ↔ Separates code := by
  refine ⟨?_,sufficient h p⟩
  rintro ⟨r,v,check,dec,reads⟩ l k u z e
  have eq := (reads l k).symm.trans ((congrArg dec e).trans (reads u z))
  have one : turn ≠ fund := fun b => one_ne_zero (congrArg Mix.inner b)
  have T := equalTurn h check strict
  have F := equalFund h check aPos
  cases l <;> cases k <;> cases u <;> cases z <;> first | rfl |
    (rw [check.2.1.1] at eq; exact False.elim (T _ eq)) |
    (rw [check.2.1.1] at eq; exact False.elim (T _ eq.symm)) |
    (rw [check.2.1.2] at eq; exact False.elim (F _ eq)) |
    (rw [check.2.1.2] at eq; exact False.elim (F _ eq.symm)) |
    (rw [check.2.1.1,check.2.1.2] at eq; exact False.elim (one eq)) |
    (rw [check.2.1.1,check.2.1.2] at eq; exact False.elim (one eq.symm))

#print axioms optimal
#print axioms rotationValue
#print axioms criterion

end
end RoleReading
