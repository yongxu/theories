import WithTheEarlierMeeting

/-! If the only intervening actors are outside X and J, U survives,
and the number of actual contacts is known, U can answer up to
two of them. The program receives no identities of unobserved
actors. Its special case depends on this small world. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval Composite.Invitation

def genuine (s : Scene G) (g : Call G) :=
  enabled s.here g.1 g.2 ∧ ¬touches X g ∧ ¬touches J g ∧
  child g ≠ U ∧ Visible (asScene (net s)) g
instance (s : Scene G) (g : Call G) : Decidable (genuine s g) := by
  unfold genuine;infer_instance

def realOutside (s : Scene G) : Script G → Prop
  | [] => True
  | g::l => genuine s g ∧ realOutside (act s g) l

def choices (s : Scene G) :=
  ((s.here \ pair ask) ×ˢ (s.here \ pair ask)).filter (genuine s)

theorem choices_exact {s : Scene G} {g : Call G} :
    g ∈ choices s ↔ genuine s g := by
  rw [choices,mem_filter,mem_product]
  apply and_iff_right_of_imp
  intro h
  have a := h.2.1
  have b := h.2.2.1
  refine ⟨mem_sdiff.mpr ⟨h.1.1,?_⟩,mem_sdiff.mpr ⟨h.1.2.1,?_⟩⟩ <;>
    simp only [ask,pair,mem_insert,mem_singleton] <;>
    unfold touches at a b <;> tauto

def readLast (x : G) : Book G → Bool
  | [] => false
  | (g,b)::r => if child g = x then b else readLast x r

def usingTime (rolesSeen : List Bool) (book : Book G) :=
  if rolesSeen = [true,false] then true else readLast T book

def predicted (l : Script G) :=
  usingTime (roles U l) (readAt U [] (events separated.here l))

theorem first_two : choices separated = {other,aside} := by decide

theorem answer_early {l : Script G} (r : realOutside separated l) (a : l.length ≤ 2) :
    predicted l = true ↔ T ∈ (sceneAfter separated l).here := by
  match l with
  | [] => change predicted [] = true ↔ T ∈ separated.here;decide
  | [g] =>
    have t := choices_exact.mpr r.1
    rw [first_two,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl <;> decide
  | [g,j] =>
    have u : ∀ e ∈ choices met, predicted [other,e] = true ↔ T ∈ (act met e).here := by decide
    have v : ∀ e ∈ choices turned, predicted [aside,e] = true ↔ T ∈ (act turned e).here := by decide
    have t := choices_exact.mpr r.1
    have z := choices_exact.mpr r.2.1
    rw [first_two,mem_insert,mem_singleton] at t
    simp only [sceneAfter]
    rcases t with rfl|rfl
    · rw [actual_break.2.1.2.2] at z ⊢;exact u j z
    · rw [actual_break.2.2.2.2] at z ⊢;exact v j z
  | _::_::_::_ => simp at a

theorem both_ordinary :
    realOutside separated (three loseL) ∧ realOutside separated (three loseT) := by
  simp only [three,realOutside,actual_break.2.1.2.2,unfolded.1.2.2]
  repeat' first | apply And.intro | decide

end Composite.Ties.Return.Gap
