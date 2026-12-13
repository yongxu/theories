import ComparisonHorizon

/-!
# An observable line in a square lattice

The two positive ports move one and two units on the line. In the plane
they move one unit east and one north. Observations have no site identifiers.
Only the initial preparations in the image of pull are equated.
-/

namespace LineAndPlane

open ComparisonHorizon FieldThreshold

noncomputable section

abbrev Plane := ℤ → ℤ → ℝ

def index (a b : ℤ) := a + 2*b
def pull (u : Profile) : Plane := fun a b => u (index a b)

def update (v : Plane) : Plane := fun a b =>
  second (v a (b-1)) (v (a-1) b) (v (a+1) b) (v a (b+1))

def runPlane (v : Plane) : ℕ → Plane
  | 0 => v
  | t+1 => update (runPlane v t)

private theorem ports (a b : ℤ) :
    index a (b-1) = index a b - 2 ∧ index (a-1) b = index a b - 1 ∧
    index (a+1) b = index a b + 1 ∧ index a (b+1) = index a b + 2 := by
  unfold index
  omega

theorem allTimes (u : Profile) (t : ℕ) :
    runPlane (pull u) t = pull (atTime u t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext a b
    obtain ⟨s,w,e,n⟩ := ports a b
    simp only [runPlane, ih, update, pull, s, w, e, n, atTime, nextLine]

def lower (v : Plane) (a b : ℤ) : Prop :=
  v a (b-1) < v a b ∨ v (a-1) b < v a b ∨ v (a+1) b < v a b ∨ v a (b+1) < v a b

def lowerLine (u : Profile) (i : ℤ) : Prop :=
  ∃ j : ℤ, 1 ≤ (j-i).natAbs ∧ (j-i).natAbs ≤ 2 ∧ u j < u i

theorem localRead (u : Profile) (a b : ℤ) :
    lower (pull u) a b ↔ lowerLine u (index a b) := by
  obtain ⟨s,w,e,n⟩ := ports a b
  simp only [lower, pull, s, w, e, n, lowerLine]
  constructor
  · rintro (h|h|h|h) <;> exact ⟨_, by omega, by omega, h⟩
  · rintro ⟨j,h,k,l⟩
    have r : j = index a b - 2 ∨ j = index a b - 1 ∨
        j = index a b + 1 ∨ j = index a b + 2 := by omega
    rcases r with r|r|r|r <;> rw [r] at l <;> tauto

/-- Seen by now, using only the four immediate comparisons in the plane. -/
def seen (c a b : ℤ) (t : ℕ) : Prop :=
  ∃ s ≤ t, lower (runPlane (pull (shifted c reference)) s) a b

theorem planeFront (c a b : ℤ) (t : ℕ) :
    seen c a b t ↔ atTop c (index a b) t := by
  simp only [seen, allTimes, localRead]
  exact localIff c (index a b) t

/-- Even after *all* observation times the classes are infinite lines. -/
theorem samePoint (a b x y : ℤ) :
    (∀ t, (seen (-1) a b t ↔ seen (-1) x y t) ∧
          (seen 1 a b t ↔ seen 1 x y t)) ↔ index a b = index x y := by
  simp only [planeFront]
  constructor
  · intro h
    exact (placement (-1) 1 |>.mpr (by decide)) _ _
      (fun _ => ⟨fun s _ => (h s).1, fun s _ => (h s).2⟩)
  · intro h
    simp only [h, iff_self, and_self, implies_true]

theorem fibre (i a b : ℤ) : index a b = i ↔ a = i-2*b := by
  unfold index
  omega

/-- On a uniform background write exactly at the origin and one step east.
The observer is one step west of the origin in both experiments. -/
def pair : Profile := fun i => if i = 0 ∨ i = 1 then 2 else 1
def adjacent : Plane := fun a b => if b = 0 then pair a else 1

theorem twoWrites :
    ¬ lowerLine pair (-1) ∧ ¬ lower adjacent (-1) 0 ∧
    lowerLine (nextLine pair) (-1) ∧ ¬ lower (update adjacent) (-1) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨j,_,_,h⟩
    norm_num [pair] at h
    split at h <;> norm_num at h
  · norm_num [lower, adjacent, pair]
  · refine ⟨-2, by decide, by decide, ?_⟩
    norm_num [nextLine, second, pair, min_def, max_def]
  · norm_num [lower, update, adjacent, second, pair, min_def, max_def]

/-! Keep the second preparation from the identification experiment. Starting
at the observer, take two east steps and lower just that endpoint. -/

def eastSeed := shifted 1 reference
def eraseLine : Profile := fun i => if i = 1 then 1 else eastSeed i
def erasePlane : Plane := fun a b =>
  if a = 1 ∧ b = 0 then 1 else pull eastSeed a b

private theorem eastAt (i : ℤ) : eastSeed i = if 0 ≤ i ∧ i ≤ 2 then 2 else 1 := by
  change atTime reference 0 (i-1) = _
  rw [front]
  split_ifs <;> first | rfl | omega

/-- The line loses a vote. The plane still has its north vote. -/
theorem oneWrite :
    ¬ lowerLine eraseLine (-1) ∧ ¬ lower erasePlane (-1) 0 ∧
    ¬ lowerLine (nextLine eraseLine) (-1) ∧ lower (update erasePlane) (-1) 0 := by
  have bottom (i : ℤ) : 1 ≤ eraseLine i := by
    unfold eraseLine
    rw [eastAt]
    split_ifs <;> norm_num
  have stays : nextLine eraseLine (-1) = 1 := by
    norm_num [nextLine, second, eraseLine, eastAt, min_def, max_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨j,_,_,h⟩
    apply (not_lt_of_ge (bottom j))
    have e : eraseLine (-1) = 1 := by
      norm_num [eraseLine, eastAt]
    rwa [e] at h
  · norm_num [lower, erasePlane, pull, index, eastAt]
  · rintro ⟨j,_,_,h⟩
    rw [stays] at h
    apply not_lt_of_ge _ h
    simp only [nextLine, second, le_max_iff, le_min_iff, bottom, and_self, or_self]
  · right
    left
    norm_num [update, erasePlane, pull, index, eastAt, second, min_def, max_def]

/-- In the *same* plane, two sites in one old class now answer differently. -/
theorem splitPoint :
    (∀ t, (seen (-1) (-1) 0 t ↔ seen (-1) 1 (-1) t) ∧
          (seen 1 (-1) 0 t ↔ seen 1 1 (-1) t)) ∧
    lower (update erasePlane) (-1) 0 ∧ ¬ lower (update erasePlane) 1 (-1) := by
  refine ⟨(samePoint _ _ _ _).mpr (by decide), oneWrite.2.2.2, ?_⟩
  norm_num [lower, update, erasePlane, pull, index, eastAt, second, min_def, max_def]

/-! Exchange only the two axes of the preparations. -/

def transpose (v : Plane) : Plane := fun a b => v b a

theorem transposeRun (v : Plane) (t : ℕ) :
    runPlane (transpose v) t = transpose (runPlane v t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext a b
    rw [runPlane, ih]
    simp only [transpose, runPlane, update, second, min_comm, max_comm]

def crossSeen (c a b : ℤ) (t : ℕ) : Prop :=
  ∃ s ≤ t, lower (runPlane (transpose (pull (shifted c reference))) s) a b

theorem crossFront (c a b : ℤ) (t : ℕ) : crossSeen c a b t ↔ seen c b a t := by
  simp only [crossSeen, seen, transposeRun, lower, transpose, or_assoc, or_comm, or_left_comm]

def agree (a b x y : ℤ) (t : ℕ) : Prop :=
  (∀ s ≤ t, seen (-1) a b s ↔ seen (-1) x y s) ∧
  (∀ s ≤ t, seen 1 a b s ↔ seen 1 x y s)

def agreeBoth (a b x y : ℤ) (t : ℕ) : Prop :=
  agree a b x y t ∧
  (∀ s ≤ t, crossSeen (-1) a b s ↔ crossSeen (-1) x y s) ∧
  (∀ s ≤ t, crossSeen 1 a b s ↔ crossSeen 1 x y s)

theorem agreeIff (a b x y : ℤ) (t : ℕ) (ht : 1 ≤ t) :
    agree a b x y t ↔ index a b = index x y ∨
      (t+2 < (index a b).natAbs ∧ t+2 < (index x y).natAbs) := by
  simp only [agree, planeFront]
  exact twoFronts _ _ t ht

/-- Exactly when does the record identify a single site? If either
coordinate is still out of reach, move along the other family's fibre. -/
theorem singletonIff (a b : ℤ) (t : ℕ) (ht : 1 ≤ t) :
    (∀ x y, agreeBoth a b x y t → a = x ∧ b = y) ↔
      (index a b).natAbs ≤ t+2 ∧ (index b a).natAbs ≤ t+2 := by
  have swap (x y : ℤ) : agreeBoth a b x y t ↔ agree a b x y t ∧ agree b a y x t := by
    simp only [agreeBoth, crossFront, agree]
  simp only [swap, agreeIff _ _ _ _ _ ht, index]
  constructor
  · intro h
    have e := h (a+1) (b-2)
    have w := h (a-1) (b+2)
    have n := h (a-2) (b+1)
    have s := h (a+2) (b-1)
    omega
  · intros
    omega

#print axioms allTimes
#print axioms localRead
#print axioms planeFront
#print axioms samePoint
#print axioms fibre
#print axioms twoWrites
#print axioms oneWrite
#print axioms splitPoint
#print axioms transposeRun
#print axioms crossFront
#print axioms agreeIff
#print axioms singletonIff

end
end LineAndPlane
