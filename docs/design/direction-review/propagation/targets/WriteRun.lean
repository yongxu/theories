import FreshBits

/-! Carry out all reads and writes in one run. At the middle tick
the two registers are read, then both overwritten. The second return
is followed by another arbitrary overwrite of its receiving register. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}
  {x y : G} {m k n : ℕ} {z z' : State G}
open scoped Classical

def put (z : State G) (i : Site G) (v : Bool) : State G :=
  fun j => if j = i then v else z j

omit [AddCommGroup G] in
theorem put_self (z : State G) (i : Site G) (v : Bool) : put z i v i = v := by simp [put]

omit [AddCommGroup G] in
theorem elsewhere (z : State G) (i : Site G) (v : Bool) (j : Site G) (h : j ≠ i) :
    put z i v j = z j := by simp [put,h]

def ReadBack (x y : G) (a b c f g h : State G → State G) (z : State G) :=
  ∀ p q r s t u v : Bool,
    let A := put z (ground 0) p
    let B := put (a A) (ground 0) q
    let C := put (b B) (ground x) r
    let F := put (put (c C) (ground y) s) (ground 0) t
    let H := put (f F) (ground x) u
    let I := put (g H) (ground 0) v
    b B (ground x) = p ∧ c C (ground 0) = r ∧ c C (ground y) = q ∧
      f F (ground x) = t ∧ g H (ground 0) = s ∧ h I (ground 0) = u

def Trial (L : Lab (State G)) (x y : G) (m k : ℕ)
    (test : (State G → Prop) → Prop) :=
  m < k ∧ k < 2*m ∧ ∃ a b c f g h,
    Run L (2*m-k) a ∧ Run L (k-m) b ∧ Run L m c ∧
    Run L m f ∧ Run L (k-m) g ∧ Run L (2*m-k) h ∧ test (ReadBack x y a b c f g h)

theorem Fresh.trial (p : Fresh L x y m k) : Trial L x y m k (fun ok => ∀ z, ok z) := by
  obtain ⟨l,i,a,b,c,f,g,h,A,B,C,F,H,I,P,Q,R,S,T,U⟩ := p
  have ne : ground y ≠ ground (0:G) := by
    intro e
    let z : State G := fun _ => false
    have d := R z (put (b z) (ground x) true) (elsewhere _ _ _)
    rw [e,Q,put_self] at d
    contradiction
  refine ⟨l,i,a,b,c,f,g,h,A,B,C,F,H,I,?_⟩
  intro z p q r s t u v
  dsimp only
  exact ⟨(P _ _ (elsewhere _ _ _)).trans (put_self _ _ _),(Q _).trans (put_self _ _ _),
    (R _ _ (elsewhere _ _ _)).trans (put_self _ _ _),(T _).trans (put_self _ _ _),
    (S _ _ (elsewhere _ _ _)).trans ((elsewhere _ _ _ _ ne).trans (put_self _ _ _)),
    (U _ _ (elsewhere _ _ _)).trans (put_self _ _ _)⟩

end
end Relay.TrackPlan
