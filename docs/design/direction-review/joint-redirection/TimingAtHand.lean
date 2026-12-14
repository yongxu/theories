import WhenToWrite
import NoOppositeShares

/-! A single optional write is now timed using local information.
Keep the original availability separate from the instant of the
write. For a lower bound we grant even arbitrary later timing. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open SharedDecision AtTheReceiver JointDecision.Raw.Four
open Division.Return.CommonField Composite JointDecision.Attempts
noncomputable section
abbrev Axes := Option (Option H)
abbrev Panel := Situation Places Axes
abbrev Timing := Panel → (Places → Bool) → Release
abbrev Decision (G : Type*) (n : ℕ) := Places → (Axes → ℤ) → View n → Option (Plan G)

/-- Timing the sole objection at step zero cannot depend on other
sites' private data. Nothing here restricts how late it may be sent.
An instant after the deadline has the effect of silence. -/
def admissible (ρ : Release) (send : Timing) :=
  (∀ r v i, ρ i ≤ send r v i) ∧
    ∀ r s i, r.rows i = s.rows i → r.data i = s.data i →
      (send r (only i) i = 0 ↔ send s (only i) i = 0)

def see (send : Timing) (ρ : Release) (n : ℕ) (r : Panel) (v : Places → Bool) (i : Places) :
    View n :=
  (if ρ i ≤ n then some (v i) else none,
    (localView r (send r v) n v i).2)

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {n : ℕ} {ρ : Release} {strict : Bool}

def timelyChoice (strict : Bool) (d : Two G) (p q : Past) (ρ : Release) (send : Timing)
    (read : Decision G n) :=
  ∀ way e old w v u,
    JointDecision.Field.inherits (changed d p q way e w (if old then 3 else 0)) middle v →
    JointDecision.Field.inherits v none u → ∀ votes i,
      let r := family (lastStock way) middle u
      acceptable strict d (which p q e) (refused old votes)
        (read i (r.rows i) (see send ρ n r votes i))

def here (ρ : Release) : Timing := fun r v i => issue (r.rows i) (ρ i) (v i)

theorem localWrite (ρ : Release) : admissible ρ (here ρ) := by
  constructor
  · intro r v i
    unfold here issue
    split
    · exact le_max_left ..
    exact le_rfl
  intro r s i e _
  simp [here,e]

theorem atHand (time : 3 ≤ n ∧ inReach ρ n) (way : Bool) (u : Shares)
    (votes : Places → Bool) (i : Places) :
    let r := family (lastStock way) middle u
    see (here ρ) ρ n r votes i = localView r (scheduled ρ) n votes i := by
  intro r
  have t : ρ i ≤ n := by simpa [distance] using time.2 i i
  have byNow : scheduled ρ i ≤ n := by
    simp only [scheduled,max_le_iff];split <;> omega
  apply Prod.ext
  · simp [see,localView,t,byNow]
  have records := congrArg Prod.snd (unchangedView way u votes i time)
  exact records

theorem byItself (fr : d.Free) (ne : p ≠ q) (time : 3 ≤ n ∧ inReach ρ n) :
    timelyChoice strict d p q ρ (here ρ) (fun _ row => feel (n := n) d p q row) := by
  intro way e old w v u x y votes i r
  have agree := atHand time way u votes i
  rw [agree]
  dsimp only [r]
  rw [sameTest]
  exact oneReading fr ne ((enough ρ n).mpr time) strict way e old w v u x y votes i

end
end InTime.LastCrossing
