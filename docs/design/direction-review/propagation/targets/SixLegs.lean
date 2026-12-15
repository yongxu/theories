import TwoSignals
import TwoTimes

/-! One schedule for all six legs. Negative start dates, zero and
positive end dates are represented by six nonnegative subintervals.
The maps on overlapping legs are literally the same maps. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

variable {x y : G} {m n i j k t : ℕ} {p q : ℕ → Site G}

/-- Readouts in chronological order at -2m, -k, -m, 0, m, k, 2m.
The three routes are 0 to x and back, 0 to y and back, then 0 to x
and back. There is no independent controller per message. -/
def Six (L : Lab (State G)) (x y : G) (m k : ℕ) :=
  m < k ∧ k < 2*m ∧ ∃ a b c f g h,
    Run L (2*m-k) a ∧ Run L (k-m) b ∧ Run L m c ∧
    Run L m f ∧ Run L (k-m) g ∧ Run L (2*m-k) h ∧
    Carries (b ∘ a) (ground 0) (ground x) ∧ Carries c (ground x) (ground 0) ∧
    Carries (c ∘ b) (ground 0) (ground y) ∧ Carries (g ∘ f) (ground y) (ground 0) ∧
    Carries f (ground 0) (ground x) ∧ Carries (h ∘ g) (ground x) (ground 0)

theorem Six.together (t : Six L x y m k) : Together L 0 x y 0 k := by
  obtain ⟨l,_,_,_,_,f,g,_,_,_,_,q,r,_,_,_,_,u,v,_⟩ := t
  exact ⟨m,k-m,by omega,.inl ⟨f,g,q,r,v,u⟩⟩

theorem undo_local {f : State G → State G} (p : Run D.localKeys n f) :
    ∃ g, Run D.localKeys n g ∧ Function.RightInverse g f := by
  induction p with
  | empty => exact ⟨_,.empty,fun _ => rfl⟩
  | rest _ ih =>
    obtain ⟨g,q,u⟩ := ih
    exact ⟨_,.rest q,u⟩
  | @next n f r _ a ih =>
    obtain ⟨g,q,u⟩ := ih
    have t := (Run.single a).serial q
    rw [Nat.add_comm] at t
    exact ⟨_,t,fun z => by
      change r (f (g (r z))) = z
      rw [u (r z),local_undo a z]⟩

omit [AddCommGroup G] in
theorem Carries.back {f g : State G → State G} {a b : Site G}
    (c : Carries f a b) (i : Function.RightInverse g f) : Carries g b a := by
  intro z
  exact (c (g z)).symm.trans (congrArg (fun w => w b) (i z))

theorem After.both (l : m < k) (u : k < 2*m) (s : After D.localKeys x y m k) :
    Six D.localKeys x y m k := by
  obtain ⟨f,g,h,F,H,K,a,b,c⟩ := s
  obtain ⟨f',p',i⟩ := undo_local F
  obtain ⟨g',q',j⟩ := undo_local H
  obtain ⟨h',r',o⟩ := undo_local K
  refine ⟨l,u,h',g',f',f,g,h,r',q',p',F,H,K,b.back ?_,a.back i,c.back ?_,c,a,b⟩
  · intro z
    simp only [Function.comp_apply,j _,o _]
  · intro z
    simp only [Function.comp_apply,i _,j _]

theorem six_local (h : Function.Surjective D.jump) (x y : G)
    (a : (D.medium h).clock.ticks x = m) (b : (D.medium h).clock.ticks y = n)
    (mn : m < n) (nm : n+5 < 2*m) :
    ∃ k, n ≤ k ∧ k ≤ n+4 ∧ Six D.localKeys x y m k := by
  subst m n
  obtain ⟨p,r⟩ := shortest h x
  obtain ⟨q,s⟩ := shortest h y
  obtain ⟨k,v,w,z⟩ := r.after s mn nm
  exact ⟨k,v,w,z.both (lt_of_lt_of_le mn v) (by omega)⟩

end
end Relay.TrackPlan
