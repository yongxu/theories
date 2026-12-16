import Collision

set_option autoImplicit false
namespace Concern.Reaction.Window

/-- Only pairs eliminated *before* the local marks form need a free site.
    Each elimination binds one site. No test of winner, identity or success
    appears in these transitions. -/
inductive Early : Nat → Pulses → Nat → Pulses → Prop where
  | busy (p) : Early 0 p 0 p
  | noL (n r) : Early n ⟨0,r⟩ 0 ⟨0,r⟩
  | noR (n l) : Early n ⟨l,0⟩ 0 ⟨l,0⟩
  | bind {n l r used rest} : Early n ⟨l,r⟩ used rest →
      Early (n+1) ⟨l+1,r+1⟩ (used+1) rest

def demand (p : Pulses) := min p.l p.r

def leftOver (p : Pulses) (n : Nat) : Pulses := ⟨p.l-n,p.r-n⟩

variable {n u : Nat} {p z : Pulses}

theorem execute (n : Nat) (p : Pulses) : ∃ u z, Early n p u z := by
  obtain ⟨l,r⟩ := p
  induction n generalizing l r with
  | zero => exact ⟨_,_,.busy _⟩
  | succ n ih =>
    cases l with
    | zero => exact ⟨_,_,.noL _ _⟩
    | succ l =>
      cases r with
      | zero => exact ⟨_,_,.noR _ _⟩
      | succ r =>
        obtain ⟨u,z,run⟩ := ih l r
        exact ⟨_,_,.bind run⟩

theorem production (run : Early n p u z) :
    u = min n (demand p) ∧ z = leftOver p u := by
  induction run with
  | busy => simp [leftOver]
  | noL => simp [leftOver,demand]
  | noR => simp [leftOver,demand]
  | bind _ ih =>
    constructor
    · simp only [demand] at ih ⊢
      omega
    · simp [ih.2,leftOver]

theorem early_iff : Early n p u z ↔ u = min n (demand p) ∧ z = leftOver p u := by
  refine ⟨production, ?_⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨a,b,ran⟩ := execute n p
  rw [← (production ran).1, ← (production ran).2]
  exact ran

/-- The rest of ordinary pair cancellation can complete after marks form.
    It gives exactly the original outcome, including silence. -/
theorem same_finish (run : Early n p u z) (endState : Pulses) :
    Settles z endState ↔ Settles p endState := by
  have eq : diff z = diff p := by
    obtain ⟨bound,rfl⟩ := production run
    simp only [diff,demand,leftOver] at *
    omega
  refine (terminal_iff ..).trans (Iff.trans ?_ (terminal_iff ..).symm)
  rw [eq]

theorem marks (run : Early n p u z) :
    (0 < z.l ↔ Left p ∨ n < demand p) ∧
    (0 < z.r ↔ Right p ∨ n < demand p) := by
  obtain ⟨bound,rfl⟩ := production run
  simp only [demand,leftOver,left_iff,right_iff,diff] at *
  omega

theorem joint_mark (run : Early n p u z) : Both z ↔ n < demand p := by
  obtain ⟨bound,rfl⟩ := production run
  simp only [Both,demand,leftOver] at *
  omega

/-- The local access rule differs from final survival exactly in overload.
    If a mark is present this still says nothing about a timely return. -/
theorem access_iff (run : Early n p u z) :
    ((0 < z.l ↔ Left p) ∧ (0 < z.r ↔ Right p)) ↔ demand p ≤ n := by
  obtain ⟨bound,rfl⟩ := production run
  simp only [demand,leftOver,left_iff,right_iff,diff] at *
  omega

end Concern.Reaction.Window
