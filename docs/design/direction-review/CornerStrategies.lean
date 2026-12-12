import ComparisonOptimum

/-!
# Optimal readout when a fixed pair misses a word

A repeated word has just one contribution to naming accuracy even if
several outcomes name different indistinguishable origins. If the two
answers never share a word, the contact restriction fixes the shape of
the remaining triangle. One pair of probes attains both separate bounds.
-/

namespace CornerStrategies

open ProbeReport AdaptiveTrials NoisyTrials FixedPair StoredMeasurement GapProbe
open CarrierFrame CornerBound CornerReadout ComparisonOptimum AgreementLimit
open scoped ComplexOrder
noncomputable section

variable {q : ℝ} {Y : Type} [Fintype Y]

def prob (q : ℝ) (A : Operator) (w : Word) := bil A (state q w) (state q w)
def names (q : ℝ) (a b : Four) (M : POVM Y) (g : Y → Method) :=
  (∑ i, prob q (M.effect i) (code a b (g i)))/4
def answers (q : ℝ) (a b : Four) (B : POVM Bool) :=
  let f := prob q (B.effect true)
  (f (code a b .reverse) + f (code a b .pass) +
    (1-f (code a b .delay)) + (1-f (code a b .hold)))/4

theorem physical (h : Rate q) (A : Operator) (w : Word) :
    prob q A w = valueAt q (event A) w := by
  have e (i : Bool) : QubitReport.rho q i = outer (vector q false i) := realInput h false i
  unfold valueAt
  rw [e,e,productRule]
  rfl

theorem binary (B : POVM Bool) : B.effect true + B.effect false = 1 := by
  simpa only [Fintype.sum_bool] using B.total

theorem valid (B : POVM Bool) : Effect (B.effect true) :=
  effect (B.positive true) (B.positive false) (binary B)

private def collect (M : POVM Y) (g : Y → Option Bool) (k : Option Bool) :=
  ∑ i, if g i = k then M.effect i else 0

private theorem collectPos (M : POVM Y) (g : Y → Option Bool) (k : Option Bool) :
    (collect M g k).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  split
  · exact M.positive i
  · exact Matrix.PosSemidef.zero

private def grouped (M : POVM Y) (g : Y → Option Bool) : Three where
  X := collect M g none
  P := collect M g (some true)
  N := collect M g (some false)
  posX := collectPos M g _
  posP := collectPos M g _
  posN := collectPos M g _
  full := by
    apply Eq.trans _ M.total
    simp only [collect,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases g i with _|b
    · simp
    · cases b <;> simp

private theorem collectValue (M : POVM Y) (g : Y → Option Bool) (k : Option Bool) (q : ℝ)
    (w : Word) :
    prob q (collect M g k) w = ∑ i, if g i = k then prob q (M.effect i) w else 0 := by
  have add (A : Y → Operator) (x : Vec) :
      bil (∑ i, A i) x x = ∑ i, bil (A i) x x := by
    simp only [bil,Matrix.sum_apply,Complex.re_sum,Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  unfold prob collect
  rw [add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split <;> simp [bil]

def leg (w u : Word) : Option Bool :=
  if u = w then none else if u = one w then some true else some false

private theorem legs (w u : Word) (miss : u ≠ opposite w) :
    u = match leg w u with
    | none => w
    | some true => one w
    | some false => two w := by
  revert w u
  decide

private theorem groupTotal (x : Y → Word) (w : Word) (miss : ∀ i, x i ≠ opposite w)
    (M : POVM Y) (q : ℝ) :
    let K := grouped M (fun i => leg w (x i))
    (∑ i, prob q (M.effect i) (x i)) =
      prob q K.X w + prob q K.P (one w) + prob q K.N (two w) := by
  simp only [grouped,collectValue,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have p := legs w (x i) (miss i)
  rcases e : leg w (x i) with _|b
  · rw [e] at p
    simp [p]
  · rw [e] at p
    cases b <;> simp [p]

theorem nameLimit {a b : Four} (miss : ¬ Separate a b) (h : Rate q)
    (M : POVM Y) (g : Y → Method) :
    names q a b M g ≤ bestName (s q) (d q) := by
  obtain ⟨k,l⟩ := missing miss
  let w := opposite k
  let x := fun i => code a b (g i)
  let K := grouped M (fun i => leg w (x i))
  have bad : ∀ i, x i ≠ opposite w := by
    have e : opposite w = k := by simp [w,opposite]
    rw [e]
    exact fun i => l _
  obtain ⟨lo,hi,_⟩ := params h
  obtain ⟨z,u,r⟩ := naming (axes h w) lo hi K.posX K.posP K.posN K.full
  apply le_trans _ (nameBound (s q) (d q) u)
  change (∑ i, prob q (M.effect i) (x i))/4 ≤ _
  obtain ⟨e,p,n⟩ := words h w
  rw [groupTotal x w bad M]
  unfold prob
  rw [e,p,n]
  exact r

private theorem geometry (r h p : Word) (f : r.1 = h.1 ∨ h.1 = p.1)
    (g : r.2 = h.2 ∨ h.2 = p.2) (x : r ≠ h) (y : h ≠ p) :
    (r = one h ∧ p = two h) ∨ (r = two h ∧ p = one h) := by
  revert r h p
  decide

private theorem triangle (h : Rate q) (B : POVM Bool) (w : Word) :
    let f := prob q (B.effect true)
    (2 - 2*f w + f (one w) + f (two w))/4 ≤ height (d q) := by
  obtain ⟨a,b,k⟩ := params h
  obtain ⟨z,u,e⟩ := comparing (axes h w) a b (valid B)
  obtain ⟨o,p,n⟩ := words h w
  dsimp only [prob]
  rw [o,p,n]
  exact e.trans (ComparisonOptimum.bound b k u)

theorem answerLimit {a b : Four} (x : near a) (y : near b) (miss : ¬ Separate a b)
    (h : Rate q) (B : POVM Bool) :
    answers q a b B ≤ height (d q) := by
  let f := prob q (B.effect true)
  let r := code a b .reverse
  let p := code a b .pass
  let k := code a b .delay
  let j := code a b .hold
  have lim (u v) : f u - f v ≤ 2*gain (d q) := pairBound h (valid B) _ _
  change (f r + f p + (1-f k) + (1-f j))/4 ≤ (1+gain (d q))/2
  by_cases rk : r = k
  · rw [rk]; linarith only [lim p j]
  by_cases kp : k = p
  · rw [kp]; linarith only [lim r j]
  by_cases rj : r = j
  · rw [rj]; linarith only [lim p k]
  by_cases jp : j = p
  · rw [jp]; linarith only [lim r k]
  have e := geometry r j p x y rj jp
  have rp : r ≠ p := by
    have neq (u : Word) : one u ≠ two u := by revert u; decide
    rcases e with ⟨m,n⟩|⟨m,n⟩ <;> rw [m,n]
    · exact neq j
    · exact (neq j).symm
  have kj : k = j := Classical.byContradiction fun c => miss ⟨rk,rj,rp,c,kp,jp⟩
  have comp : (2 - 2*f j + f (one j) + f (two j))/4 ≤ (1+gain (d q))/2 :=
    triangle h B j
  rcases e with ⟨m,n⟩|⟨m,n⟩ <;> rw [m,n,kj] <;> linarith only [comp]

def choose : Option Bool → Method
  | none => .delay
  | some true => .reverse
  | some false => .pass

/-- The pair (6,9), (3,5). R is 11, P is 00 and D and H are both 01. -/
theorem dedicatedOptima (h : Rate q) :
    ∃ (M : POVM (Option Bool)) (B : POVM Bool),
      names q dedicated.first (dedicated.second false) M choose = bestName (s q) (d q) ∧
      answers q dedicated.first (dedicated.second false) B = height (d q) := by
  obtain ⟨a,b,e⟩ := params h
  obtain ⟨z,u,r⟩ := maximum a b e
  have v : atName (s q) (d q) ∈ Set.Icc (0:ℝ) 1 := (Classical.choose_spec (nameMax _ _)).1
  let w : Word := (false,true)
  let F := axes h w
  let N := sample F v
  let T := sample F u
  refine ⟨N.asNames,T.asAnswers,?_,?_⟩
  · unfold names
    rw [Fintype.sum_option,Fintype.sum_bool]
    change (prob q N.X w + (prob q N.P (one w) + prob q N.N (two w)))/4 = _
    obtain ⟨l,m,n⟩ := words h w
    unfold prob
    rw [l,m,n,← add_assoc]
    exact (reaches F v (s q) (d q)).1
  · let f := prob q (T.P+T.N)
    have tot : f w + prob q T.X w = 1 := by
      unfold f prob
      rw [← CarrierFrame.add,T.full,ComparisonOptimum.norm h]
    change (f (one w) + f (two w) + (1-f w) + (1-f w))/4 = _
    have hit : (2*prob q T.X w + f (one w) + f (two w))/4 = height (d q) := by
      obtain ⟨l,m,n⟩ := words h w
      unfold f prob
      rw [l,m,n]
      exact (reaches F u (s q) (d q)).2.trans r
    linarith only [tot,hit]

#print axioms physical
#print axioms nameLimit
#print axioms answerLimit
#print axioms dedicatedOptima

end
end CornerStrategies
