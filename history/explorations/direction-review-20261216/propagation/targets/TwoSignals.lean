import Crossing

/-! Two bits move in one program. At a shared edge a single swap
moves both. At disjoint edges select both switches. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

variable {x y : G} {m n i j k t : ℕ} {p q : ℕ → Site G}

theorem Along.out (r : D.Along p m) : D.Along (p ∘ outward m) (2*m) := by
  intro t h
  simp only [Function.comp_apply,outward]
  by_cases l : t < m
  · rw [min_eq_left (by omega),min_eq_left (by omega)]
    exact r t l
  · rw [min_eq_right (by omega),min_eq_right (by omega)]
    exact (show D.Edge _ _ from (by
      rw [show 2*m-t = 2*m-(t+1)+1 by omega]
      exact (r _ (by omega)).back))

theorem Along.home (r : D.Along q n) : D.Along (q ∘ homeward n k) k := by
  intro t h
  simp only [Function.comp_apply,homeward]
  by_cases l : k-t ≤ n
  · rw [min_eq_right l,min_eq_right (by omega),show k-t = k-(t+1)+1 by omega]
    exact (r _ (by omega)).back
  · rw [min_eq_left (by omega),min_eq_left (by omega)]
    exact D.loop _

theorem paired {A B : ℕ → Site G} (a : D.Along A m) (b : D.Along B k)
    (c : Clear A B k) (l : k ≤ m) (r : i ≤ j) (s : j ≤ k) :
    ∃ f, Run D.localKeys (j-i) f ∧ Carries f (A i) (A j) ∧ Carries f (B i) (B j) := by
  induction j,r using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact ⟨_,.empty,fun _ => rfl,fun _ => rfl⟩
  | succ j z ih =>
    obtain ⟨f,p,u,v⟩ := ih (by omega)
    obtain ⟨e,t,d⟩ := c _ s
    have joint : ∃ g, D.localKeys g ∧ Carries g (A j) (A (j+1)) ∧
        Carries g (B j) (B (j+1)) := by
      by_cases x : A j = B (j+1)
      · obtain ⟨w,h⟩ := a j (by omega)
        refine ⟨_,D.included _ ⟨w,rfl⟩,?_,?_⟩
        · intro z
          change z (D.swap w (A (j+1))) = z (A j)
          rw [← h,D.inverse]
        · intro z
          change z (D.swap w (B (j+1))) = z (B j)
          rw [← x,h,d.mp x]
      · exact parallel_step (a _ (by omega)) (b _ s) e t x (mt d.mpr x)
    obtain ⟨g,y,w,h⟩ := joint
    rw [Nat.succ_sub z]
    exact ⟨_,.next p y,u.serial w,v.serial h⟩

/-- Split the program at the first two receptions. -/
def After (L : Lab (State G)) (x y : G) (m k : ℕ) :=
  ∃ f g h, Run L m f ∧ Run L (k-m) g ∧ Run L (2*m-k) h ∧
    Carries f (ground 0) (ground x) ∧ Carries (h ∘ g) (ground x) (ground 0) ∧
    Carries (g ∘ f) (ground y) (ground 0)

theorem Short.after (r : D.Short x m p) (s : D.Short y n q)
    (mn : m < n) (nm : n+5 < 2*m) :
    ∃ k, n ≤ k ∧ k ≤ n+4 ∧ After D.localKeys x y m k := by
  obtain ⟨k,v,w,l⟩ := r.crossing s mn nm
  let A := p ∘ outward m
  let B := q ∘ homeward n k
  have left : D.Along A (2*m) := r.along.out
  have right : D.Along B k := s.along.home
  obtain ⟨f,i,u,b⟩ := paired left right l (by omega) (Nat.zero_le m) (by omega)
  obtain ⟨g,j,c,d⟩ := paired left right l (by omega) (show m ≤ k by omega) le_rfl
  have rest := (D.solo _ _ _).mpr (D.direct_iff.mpr
    (left.part (show k ≤ 2*m by omega) le_rfl))
  obtain ⟨h,z,t⟩ := rest
  have start : A 0 = ground 0 := by simp [A,outward,r.start]
  have tip : A m = ground x := by simp [A,outward,show 2*m-m = m by omega,r.finish]
  have stop : A (2*m) = ground 0 := by simp [A,outward,r.start]
  have far : B 0 = ground y := by simp [B,homeward,min_eq_left v,s.finish]
  have home : B k = ground 0 := by simp [B,homeward,s.start]
  rw [Nat.sub_zero] at i
  refine ⟨k,v,w,f,g,h,i,j,z,?_,?_,?_⟩
  · rwa [← start,← tip]
  · rw [← tip,← stop]
    exact c.serial (carries_of_sends t)
  · rw [← far,← home]
    exact b.serial d

end
end Relay.TrackPlan
