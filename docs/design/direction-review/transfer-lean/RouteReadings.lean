import DelayTest
import OutcomeSeries

/-!
# When new distinctions are forced along the route itself

Finite range is only required on the action sequence, not on the
world or its alternatives. This is a restriction on the descriptions
of the ends, not on a policy implementing the choices.
-/
set_option autoImplicit false
namespace RouteReadings

open Intrinsic Intrinsic.System Possibility CommonOrigin Ongoing Fulfillment
open Unfinished ReadingRoute ReadingSize DelayTest

universe u v
variable {S : Type u} {V : Type v} {D : System S} (s : Sequence D) (q : S → V)

def Occurs (b : V) := ∃ i, q (s.atTime i) = b

def Leaves := ∀ n, ∃ m, ∀ i, i ≤ n → ∀ j, m ≤ j → q (s.atTime i) ≠ q (s.atTime j)

/-- A single actual denial after a given prefix can certify that
no reading of that prefix will ever return after a certain time. -/
theorem leaves (many : Repeated s) (free : ¬ ForcedDelay s q) : Leaves s q := by
  intro n
  obtain ⟨k,le,x,bad⟩ := many n
  have done : Hit s (Avoid D q x) := Classical.byContradiction fun never =>
    free ((forcedIff s q).mpr ⟨x,(unionIff s _).mpr ⟨k,bad⟩,never⟩)
  obtain ⟨m,h⟩ := done
  have c := clear D q (D.Reach x)
  refine ⟨m,?_⟩
  intro i before j after eq
  have yes := c.2.1 _ (c.1 (later s after) h) _ eq.symm
  exact missed D q x ⟨x,.refl _,
    c.1 ((later s (Nat.le_trans before le)).tail (s.available _ _ bad)) yes⟩

theorem collected (values : List V) :
    ∃ n, ∀ b ∈ values, Occurs s q b → ∃ i, i ≤ n ∧ q (s.atTime i) = b := by
  induction values with
  | nil => exact ⟨0,fun _ h => nomatch h⟩
  | cons b bs ih =>
    obtain ⟨n,h⟩ := ih
    by_cases seen : Occurs s q b
    · obtain ⟨j,rfl⟩ := seen
      refine ⟨max j n,?_⟩
      intro v m e
      cases m with
      | head => exact ⟨j,Nat.le_max_left ..,rfl⟩
      | tail _ k =>
        obtain ⟨i,l,u⟩ := h _ k e
        exact ⟨i,Nat.le_trans l (Nat.le_max_right ..),u⟩
    · refine ⟨n,?_⟩
      intro v m e
      cases m with
      | head => exact (seen e).elim
      | tail _ k => exact h _ k e

theorem infinite (escape : Leaves s q) : ¬ FinitePred (Occurs s q) := by
  rintro ⟨bs,cover⟩
  obtain ⟨n,h⟩ := collected s q bs
  obtain ⟨m,no⟩ := escape n
  have seen : Occurs s q (q (s.atTime m)) := ⟨m,rfl⟩
  obtain ⟨i,le,eq⟩ := h _ (cover _ seen) seen
  exact no i le m (Nat.le_refl _) eq

theorem finite (many : Repeated s) (fin : FinitePred (Occurs s q)) :
    ForcedDelay s q :=
  Classical.byContradiction fun free => infinite s q (leaves s q many free) fin

theorem allMet (many : Repeated s) {f : (S → Prop) → Prop} (ok : Fits s q f)
    (each : ∀ p, f p → May D (s.atTime 0) p → Hit s p) : Leaves s q := by
  apply leaves s q many
  intro force
  obtain ⟨p,h,l,no⟩ := force f ok
  exact no (each p h (l 0))

theorem oneIff : Goals s 1 ↔ JointGoal (visit s) := by
  constructor
  · rintro ⟨ps,len,fit⟩
    match ps with
    | [] =>
      apply jointGoalIff.mpr
      intro n
      refine ⟨_,.refl _,?_⟩
      intro x bad
      obtain ⟨_,m,_⟩ := reason s id
        ⟨fit,fun _ m => nomatch m⟩ bad
      exact nomatch m
    | [p] =>
      have eq : (fun g => g ∈ [p]) = (fun g => g = p) :=
        funext fun _ => propext List.mem_singleton
      rw [eq] at fit
      exact ⟨p,fit⟩
    | _::_::_ => simp at len
  · rintro ⟨p,ok⟩
    refine ⟨[p],Nat.le_refl _,?_⟩
    have eq : (fun g => g ∈ [p]) = (fun g => g = p) :=
      funext fun _ => propext List.mem_singleton
    rw [eq]
    exact ok

theorem twoIff (full : Full s) :
    Alphabet s 2 ↔ Together (visit s) ∧ ∃ n, QuietFrom s n :=
  (sizeIff s 1).trans ((oneIff s).trans (Ongoing.singleIff s full))

/-- Strictly a minimum for *some* explanation. A family whose members
are actually achieved may require infinitely many readings. -/
theorem sharp (full : Full s) (many : Repeated s) (sep : Separated s) :
    Alphabet s 3 ∧ ¬ Alphabet s 2 := by
  constructor
  · obtain ⟨c,_,_,_,ok,_⟩ := two s sep many
    let p := Exit s c
    let r := Exit s (fun n => ¬ c n)
    have eq : (fun g => g ∈ [p,r]) = (fun g => g = p ∨ g = r) := by
      funext g
      simp
    apply (sizeIff s 2).mpr
    refine ⟨[p,r],Nat.le_refl _,?_⟩
    rw [eq]
    exact ok
  · exact fun h => (Fulfillment.repeatedIff s).mp many ((twoIff s full).mp h).2

#print axioms leaves
#print axioms collected
#print axioms infinite
#print axioms finite
#print axioms allMet
#print axioms oneIff
#print axioms twoIff
#print axioms sharp

end RouteReadings
