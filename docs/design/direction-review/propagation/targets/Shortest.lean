import LocalKeys

/-! Parameterize shortest paths by integer time. A site shared by
two shortest paths from one origin is at the same distance on both. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

def Along (D : TrackPlan G) (p : ℕ → Site G) (m : ℕ) :=
  ∀ i < m, D.Edge (p i) (p (i+1))

variable {m n i j : ℕ} {p q : ℕ → Site G} {u v : Site G}

theorem route (r : (survey G).Via D.controls m u v) :
    ∃ p, D.Along p m ∧ p 0 = u ∧ p m = v := by
  have more {x y z : Site G} {k : ℕ}
      (a : ∃ p, D.Along p k ∧ p 0 = x ∧ p k = y) (b : D.Edge y z) :
      ∃ p, D.Along p (k+1) ∧ p 0 = x ∧ p (k+1) = z := by
    obtain ⟨p,r,i,j⟩ := a
    refine ⟨fun t => if t ≤ k then p t else z,?_,by simpa,by simp⟩
    intro t h
    simp only [if_pos (show t ≤ k by omega)]
    split
    · exact r _ (by omega)
    · rw [show t = k by omega,j]
      exact b
  induction r with
  | stay a => exact ⟨fun _ => a,fun _ h => (Nat.not_lt_zero _ h).elim,rfl,rfl⟩
  | wait _ ih => exact more ih (D.loop _)
  | next _ a ih => exact more ih ((D.adjacent _ _).mp a)

theorem Along.part (r : D.Along p m) (ij : i ≤ j) (jm : j ≤ m) :
    (survey G).Via D.controls (j-i) (p i) (p j) := by
  induction j,ij using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact .stay _
  | succ j l ih =>
    rw [Nat.succ_sub l]
    exact .next (ih (by omega)) ((D.adjacent _ _).mpr (r j jm))

structure Short (D : TrackPlan G) (x : G) (m : ℕ) (p : ℕ → Site G) : Prop where
  along : D.Along p m
  start : p 0 = ground 0
  finish : p m = ground x
  best : ∀ k, (survey G).Via D.controls k (ground 0) (ground x) → m ≤ k

theorem shortest (h : Function.Surjective D.jump) (x : G) :
    ∃ p, D.Short x ((D.medium h).clock.ticks x) p := by
  let M := D.medium h
  obtain ⟨p,i,j,k⟩ := route ((D.direct_iff (i := ground 0) (j := ground x)).mp
    (fastest (M.reach x)))
  exact ⟨p,i,j,k,fun _ q => (duration_le (M.reach x)).mpr (D.direct_iff.mpr q)⟩

variable {x y : G}

theorem Short.on_time (r : D.Short x m p) (s : D.Short y n q)
    (a : i ≤ m) (b : j ≤ n) (e : p i = q j) : j ≤ i := by
  have f := r.along.part (Nat.zero_le _) a
  rw [Nat.sub_zero,r.start,e] at f
  have g := s.along.part b le_rfl
  rw [s.finish] at g
  have h := s.best _ (f.serial g)
  omega

theorem Short.at_level (r : D.Short x m p) (s : D.Short y n q)
    (a : i ≤ m) (b : j ≤ n) (e : p i = q j) : i = j :=
  le_antisymm (s.on_time r b a e.symm) (r.on_time s a b e)

end
end Relay.TrackPlan
