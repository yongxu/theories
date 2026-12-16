import Pairing

set_option autoImplicit false

/-!
One trace releases one pulse when both of its ends are matched. The two
alternatives have the same first feature and different second features.
Exchange which alternative carries which consequence while keeping the
two incoming pathways and a common ongoing activity unchanged.
-/
namespace Concern.Reaction
universe u v
variable {A : Type u} {B : Type v}

/-- The same ongoing imbalance on both presentations. It is measured in
    advance, and is not a privileged consequence or an entry in memory. -/
def ongoing (n : Nat) : Pulses := ⟨n+1,n⟩

/-- In a balanced background a single copy would suffice to detect silence,
    but silence is not evidence that either action was accepted. Here both
    presentations give a strict outcome, even before sensitivity appears. -/
def Sensitive (z p : Pulses) := Opposite (test z p) (test z (swap p))

theorem sensitivity_iff (z p : Pulses) :
    Sensitive z p ↔ (diff z < 2 * diff p ∧ -2 * diff p < diff z) ∨
      (diff z < -2 * diff p ∧ 2 * diff p < diff z) := by
  simp only [Sensitive,Opposite,test,mix,left_iff,right_iff,diff,swap]
  omega

theorem unit_iff (n : Nat) (p : Pulses) :
    Sensitive (ongoing n) p ↔ diff p ≠ 0 := by
  refine (sensitivity_iff ..).trans ?_
  have h : diff (ongoing n) = 1 := by simp only [diff,ongoing]; omega
  omega

theorem switched_on_iff (n : Nat) (emit : A → B → Pulses)
    (a c : A) (b d : B) (tail : Trace A B)
    (quiet : ¬ Sensitive (ongoing n) (pool emit ((a,b)::(c,d)::tail))) :
    Sensitive (ongoing n) (pool emit ((a,d)::(c,b)::tail)) ↔
    diff (emit a b) + diff (emit c d) ≠ diff (emit a d) + diff (emit c b) := by
  have zero : diff (pool emit ((a,b)::(c,d)::tail)) = 0 :=
    Decidable.byContradiction fun h => quiet ((unit_iff ..).2 h)
  refine (unit_iff ..).trans ?_
  simp only [pool,diff_mix] at zero ⊢
  omega

/-- Exchanging both routes is covariant, including the ongoing activity. -/
theorem reverse_ports (z p : Pulses) :
    Left (test (swap z) (swap p)) ↔ Right (test z p) :=
  swap_left (test z p)

variable [DecidableEq A] [DecidableEq B]

def matchPair (a : A) (b d : B) (i : A) (j : B) : Pulses :=
  ⟨if i = a ∧ j = b then 1 else 0, if i = a ∧ j = d then 1 else 0⟩

def evoke (a : A) (b d : B) := pool (matchPair a b d)

theorem reroute (a : A) (b d : B) (h : Trace A B) :
    evoke a d b h = swap (evoke a b d h) := by
  unfold evoke
  induction h with
  | nil => rfl
  | cons t tail ih =>
    cases t
    simp only [pool,ih]
    rfl

/-- A single exchange with arbitrary surrounding memory. The signs arise
    from which two ends were co-present, not from a sign attached to a cue. -/
theorem direct (a c : A) (b d : B) (ac : a ≠ c) (bd : b ≠ d) (h : Trace A B) :
    evoke a b d ((a,b)::(c,d)::h) = mix ⟨1,0⟩ (evoke a b d h) := by
  simp [evoke,pool,matchPair,mix,Ne.symm ac,bd]

theorem crossed (a c : A) (b d : B) (ac : a ≠ c) (bd : b ≠ d) (h : Trace A B) :
    evoke a b d ((a,d)::(c,b)::h) = mix ⟨0,1⟩ (evoke a b d h) := by
  simp [evoke,pool,matchPair,mix,Ne.symm ac,Ne.symm bd]

/-- One reachable switch from any balanced exposure to opposite strict
    survivors under exchange of the consequences. The same background
    works for every population size. All four isolated responses are live. -/
theorem recruit (a c : A) (b d : B) (ac : a ≠ c) (bd : b ≠ d)
    (h : Trace A B) (n : Nat)
    (even : diff (evoke a b d ((a,b)::(c,d)::h)) = 0)
    (reserve : Both (evoke a b d h)) :
    let old := (a,b)::(c,d)::h
    let new := (a,d)::(c,b)::h
    let act := fun (i j : B) (t : Trace A B) => test (ongoing n) (evoke a i j t)
    Same old new ∧
    (Both (evoke a b d old) ∧ Both (evoke a b d new)) ∧
    (Left (act b d old) ∧ Left (act d b old)) ∧
    (Right (act b d new) ∧ Left (act d b new)) := by
  refine ⟨switch_same .., ?_⟩
  dsimp only
  rw [reroute a b d, reroute a b d, direct a c b d ac bd h, crossed a c b d ac bd h]
  rw [direct a c b d ac bd h] at even
  simp only [Both,left_iff,right_iff,test,ongoing,diff,mix,swap] at *
  omega

end Concern.Reaction
