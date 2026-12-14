import UnitEnd

/-! Responses on surviving roles. There is no lookup of a third
party, elapsed time, graph degree or desired outcome. -/
namespace Division.Return
variable {I K : Type} [Fintype K] {s : Stock I K} {i j k : I}

def Ready (s : Stock I K) (i j : I) :=
  i ≠ j ∧ gain (s i) (s j) = 1 ∧ Compatible (s i) (s j)

theorem Ready.on (r : Ready s i j) : Meets s i j :=
  ⟨r.1,by rw [r.2.1]; decide⟩

variable [DecidableEq I]

def step (s : Stock I K) (i j a : I) :=
  if a = i then back (s i) (s j) else if a = j then forth (s i) (s j) else s a

theorem source (s : Stock I K) (i j : I) : step s i j i = back (s i) (s j) := by
  simp [step]

theorem target (s : Stock I K) (ne : i ≠ j) : step s i j j = forth (s i) (s j) := by
  simp [step,ne.symm]

theorem outside (s : Stock I K) (a : k ≠ i) (b : k ≠ j) : step s i j k = s k := by
  simp [step,a,b]

theorem restored (r : Ready s i j) :
    pay s i j i = (fun _ => 0) ∧ size (step s i j i) = 1 ∧
    gain (step s i j i) (step s i j j) = 1 ∧
    size (step s i j i) + size (step s i j j) = size (s i) + size (s j) := by
  rw [source,target s r.1]
  have p := paid_back r.2.2
  exact ⟨spent r.2.1,p.2.1.trans r.2.1,p.1.trans r.2.1,preserved r.2.2⟩

/-- Reversing a unit-receiver pulse does not imply the reverse
operation can carry any net response to a new place. -/
theorem still (r : Ready s i j) (h : size (s i) = 1) : step s i j = s := by
  obtain ⟨a,b⟩ := idle h r.2.1
  funext l
  by_cases x : l = i
  · subst l; rw [source,a]
  by_cases y : l = j
  · subst l; rw [target s r.1,b]
  exact outside _ x y

theorem third (r : Ready s i j) (one : size (s j) = 1)
    (a : k ≠ i) (b : k ≠ j) (apart : gain (s k) (s j) = 0) :
    gain (step s i j k) (step s i j i) = 0 ∧
    gain (step s i j k) (step s i j j) = gain (s k) (s i) := by
  obtain ⟨x,y⟩ := returns one r.2.1
  rw [outside s a b,source,target s r.1,x,y,swap (s k) (scale _ _),scale_gain,
      swap (s k) (shift _ _ _),shift_gain,swap (s j) (s k),apart,swap (s i) (s k)]
  simp

/-- A newly available route supports an actual one-unit correction.
The data rule for this extra use is the original paid transfer. -/
theorem open_route (r : Ready s i j) (one : size (s j) = 1)
    (a : k ≠ i) (b : k ≠ j) (apart : gain (s k) (s j) = 0)
    (before : gain (s k) (s i) = 1) (v : Values I) (x : ℤ) :
    ¬Meets s j k ∧ Allowed (step s i j) [(j,k)] ∧
    exchange (step s i j) (adjust v j x) [(j,k)] k =
      exchange (step s i j) v [(j,k)] k + x := by
  have e : gain (step s i j j) (step s i j k) = 1 :=
    (swap _ _).trans ((third r one a b apart).2.trans before)
  refine ⟨fun m => m.rev.2 apart,⟨⟨b.symm,by rw [e]; decide⟩,trivial⟩,?_⟩
  rw [exchange,exchange,exchange,exchange,(passes_unit _ b.symm e).2,
    (passes_unit _ b.symm e).2]
  simp [adjust,spike,b,add_assoc]

end Division.Return
