import FiniteReach

/-! Simultaneous departures. One program must transmit both inputs
for arbitrary initial bits, with a readout in the middle. No
extra writes into the medium are available after launch. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

def Carries (f : State G → State G) (i j : Site G) :=
  ∀ z, f z j = z i

variable {f g : State G → State G} {i j k : Site G} {m n : ℕ}

omit [AddCommGroup G] in
theorem Carries.sends (r : Carries f i j) : Sends f (port i) (port j) :=
  fun _ z h => (r z).trans h

omit [AddCommGroup G] in
theorem carries_of_sends (r : Sends f (port i) (port j)) : Carries f i j :=
  fun z => r (z i) z rfl

omit [AddCommGroup G] in
theorem Carries.serial (r : Carries f i j) (s : Carries g j k) :
    Carries (g ∘ f) i k := fun z => (s (f z)).trans (r z)

theorem global_shift (p : Run D.controls m f) (z : G) (x : State G) (i : Site G) :
    f x (move z i) = f (x ∘ move z) i := by
  induction p generalizing i with
  | empty => rfl
  | rest _ ih => exact ih i
  | @next _ _ _ _ a ih =>
    obtain ⟨d,rfl⟩ := a
    simp only [Function.comp_apply,act,D.equivariant,ih]

theorem onto (p : Run D.controls m f) : Function.Surjective f := by
  obtain ⟨w,_,rfl⟩ := D.word.mp p
  intro x
  exact ⟨D.play w.reverse x,by simpa using D.play_reverse w.reverse x⟩

theorem Carries.shift (r : Carries f (ground x) (ground y))
    (p : Run D.controls m f) (u : G) :
    Carries f (ground u) (ground (u+(y-x))) := by
  intro q
  rw [show u+(y-x) = u-x+y by abel]
  change f q (move (u-x) (ground y)) = _
  rw [global_shift p,r]
  simp [move,ground]

/-- Budget m before reading the first output and n further
steps before reading the second output. -/
def Two (L : Lab (State G)) (x y u v : G) (m n : ℕ) :=
  ∃ f g, Run L m f ∧ Run L n g ∧ Carries f (ground x) (ground y) ∧
    Carries (g ∘ f) (ground u) (ground v)

theorem two_iff (h : Function.Surjective D.jump) (x y u v : G) (m n : ℕ) :
    Two D.controls x y u v m n ↔
      (D.medium h).clock.ticks (y-x) ≤ m ∧
      (D.medium h).clock.ticks ((v-u)-(y-x)) ≤ n := by
  rw [show (v-u)-(y-x) = v-(u+(y-x)) by abel,
    ← (D.medium h).sends,← (D.medium h).sends]
  constructor
  · rintro ⟨f,g,p,q,r,s⟩
    refine ⟨⟨_,p,r.sends⟩,g,q,Carries.sends ?_⟩
    intro z
    obtain ⟨z,rfl⟩ := onto p z
    exact (s z).trans ((r.shift p u) z).symm
  · rintro ⟨⟨f,p,r⟩,g,q,s⟩
    have i := carries_of_sends (i := ground x) (j := ground y) r
    exact ⟨f,g,p,q,i,(i.shift p u).serial (carries_of_sends s)⟩

def Together (L : Lab (State G)) (x y u v : G) (k : ℕ) :=
  ∃ m n : ℕ, m+n ≤ k ∧ (Two L x y u v m n ∨ Two L u v x y m n)

theorem together_iff (h : Function.Surjective D.jump) (x y u v : G) (k : ℕ) :
    Together D.controls x y u v k ↔
      min ((D.medium h).clock.ticks (y-x)) ((D.medium h).clock.ticks (v-u)) +
      (D.medium h).clock.ticks ((v-u)-(y-x)) ≤ k := by
  have neg := D.symmetric h ((v-u)-(y-x))
  rw [neg_sub] at neg
  unfold Together
  simp only [two_iff h,neg]
  constructor
  · rintro ⟨m,n,l,p⟩
    omega
  · intro i
    exact ⟨_,_,i,by omega⟩

end
end Relay.TrackPlan
