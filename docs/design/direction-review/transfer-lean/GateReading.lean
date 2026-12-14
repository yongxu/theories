import StrictRecord
import OldUse

/-!
# Two fixed interpretations of an observed contrast

Both orientations of the apparatus must be available. A strict response
is recorded using the original verified two-way protocol. Neither an
unobserved trial nor a balanced collision is a rejection.
-/
set_option autoImplicit false
namespace GateReading

open Concern.Reaction Concern.Reaction.OldUse StrictRecord
abbrev Run := Gate → Bool → Pulses
abbrev Label := Gate → Bool

/-- Name of the left option in the straight placement. Reverse the
placement to swap the names, holding the background fixed. -/
def means : Label := fun _ => true
def polarity : Label := fun g => g != .invert

def won (p : Pulses) (left b : Bool) :=
  (Left p ∧ left = b) ∨ (Right p ∧ (!left) = b)

def observed (run : Run) (g : Gate) (left b : Bool) :=
  ∃ s : Bool, won (run g s) (if s then left else !left) b

/-- Select any family of externally supplied uses, under both live and
inverted valuation. Off has no polarity label in this protocol. -/
def seen (run : Pulses → Run) (U : Pulses → Prop) (code : Label) (b : Bool) :=
  ∃ p, U p ∧ ∃ g, (g = .live ∨ g = .invert) ∧ observed (run p) g (code g) b

def fits (run : Pulses → Run) (U : Pulses → Prop) (code : Label) :=
  Concern.Fits id (StrictRecord.log (seen run U code))

variable {z : Gate → Pulses} {a m p : Pulses} {U : Pulses → Prop}

theorem absent (z : Gate → Pulses) (a m p : Pulses) (g : Gate) (left b : Bool) :
    ¬ observed (assay z a m p) g left (!b) ↔
      (diff (z g)).natAbs ≤
        if left = b then diff a + diff (pass g (mix m p))
        else -(diff a + diff (pass g (mix m p))) := by
  unfold observed assay
  generalize he : pass g (mix m p) = w
  cases left <;> cases b <;>
    simp [Bool.exists_bool,won,route,left_iff,right_iff,diff,mix,swap] <;> omega

theorem rule (run : Pulses → Run) (U : Pulses → Prop) (code : Label) :
    fits run U code ↔
      ∃ b : Bool, ∀ p, U p →
        (¬ observed (run p) .live (code .live) (!b)) ∧
        (¬ observed (run p) .invert (code .invert) (!b)) := by
  rw [fits,names]
  constructor
  · intro co
    have one : ∃ b : Bool, ¬ seen run U code (!b) := by
      by_cases h : seen run U code true
      · exact ⟨true,fun m => co ⟨h,m⟩⟩
      · exact ⟨false,h⟩
    obtain ⟨b,no⟩ := one
    exact ⟨b,fun p u => ⟨fun h => no ⟨p,u,.live,.inl rfl,h⟩,
      fun h => no ⟨p,u,.invert,.inr rfl,h⟩⟩⟩
  · rintro ⟨b,all⟩ ⟨first,other⟩
    have lose : seen run U code (!b) := by cases b <;> assumption
    obtain ⟨p,m,g,(rfl|rfl),h⟩ := lose
    · exact (all p m).1 h
    · exact (all p m).2 h

/-- The background may differ between the two gates. Even when one
orientation ties, any strict result in the other orientation still counts. -/
def allows (z : Gate → Pulses) (code : Label) (b : Bool) (d e : Int) :=
  ((diff (z .live)).natAbs : Int) ≤
    (if code .live = b then d + e else -(d + e)) ∧
  ((diff (z .invert)).natAbs : Int) ≤
    (if code .invert = b then d - e else -(d - e))

theorem test (z : Gate → Pulses) (a m : Pulses) (U : Pulses → Prop) (code : Label) :
    fits (assay z a m) U code ↔ ∃ b, ∀ p, U p →
      allows z code b (diff a) (diff m + diff p) := by
  have inv (r : Pulses) : diff (swap r) = -diff r := by simp [diff,swap]; omega
  rw [rule]
  simp only [absent,pass,inv,diff_mix,Int.sub_eq_add_neg,allows]

structure Span (U : Pulses → Prop) (lo hi : Int) : Prop where
  lower : ∃ p, U p ∧ diff p = lo
  upper : ∃ p, U p ∧ diff p = hi
  inside : ∀ p, U p → lo ≤ diff p ∧ diff p ≤ hi

variable {lo hi : Int}

theorem endpoints (range : Span U lo hi) (z : Gate → Pulses) (a m : Pulses) (code : Label) :
    fits (assay z a m) U code ↔
      ∃ b, allows z code b (diff a) (diff m + lo) ∧
        allows z code b (diff a) (diff m + hi) := by
  rw [test]
  constructor
  · rintro ⟨b,ok⟩
    obtain ⟨l,x,rfl⟩ := range.lower
    obtain ⟨h,y,rfl⟩ := range.upper
    exact ⟨b,ok _ x,ok _ y⟩
  · rintro ⟨b,l,h⟩
    refine ⟨b,fun p m => ?_⟩
    have bound := range.inside p m
    unfold allows at *
    by_cases c : code .live = b <;> by_cases d : code .invert = b <;>
      simp only [c,d,if_true,if_false] at l h ⊢ <;> omega

/-- The strength w is the extreme differential in either direction,
not the number of trials. Only the endpoints need actually occur. -/
theorem meansIff {w k : Nat} (range : Span U (-(w : Int)) w)
    (live : (diff (z .live)).natAbs = k) (inv : (diff (z .invert)).natAbs = k) :
    fits (assay z a m) U means ↔ (diff m).natAbs + w + k ≤ (diff a).natAbs := by
  rw [endpoints range]
  simp [Bool.exists_bool,allows,means,live,inv]
  omega

theorem polarityIff {w k : Nat} (range : Span U (-(w : Int)) w)
    (live : (diff (z .live)).natAbs = k) (inv : (diff (z .invert)).natAbs = k) :
    fits (assay z a m) U polarity ↔ (diff a).natAbs + w + k ≤ (diff m).natAbs := by
  rw [endpoints range]
  simp [Bool.exists_bool,allows,polarity,live,inv]
  omega

#print axioms absent
#print axioms rule
#print axioms test
#print axioms endpoints
#print axioms meansIff
#print axioms polarityIff

end GateReading
