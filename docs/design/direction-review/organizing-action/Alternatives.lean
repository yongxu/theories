import Loop
import TwoReadings

/-! A rival mechanism can ignore the hidden detail even when the actual
response uses it. What can the original experiments establish? -/
set_option autoImplicit false
namespace Organizing
open Dao.Core.Continuation
universe u v w z

/-- Replace the state passed to the responder before *each* response.
Do not reset the physical state to which the word is applied. -/
theorem replay {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    {step : S → A → S} {ask : C → S → Prop} {respond : S → B → List A}
    (ok : Preserves step ask respond) (standIn : S → S)
    (safe : ∀ s, Same step ask s (standIn s))
    {s t : S} (e : Same step ask s t) (w : List (A ⊕ B)) :
    Same step ask (w.foldl (extendStep step (run step respond)) s)
      (w.foldl (extendStep step (run step (fun x => respond (standIn x)))) t) := by
  induction w generalizing s t with
  | nil => exact e
  | cons a w ih =>
    apply ih
    cases a with
    | inl a => exact sameStep e a
    | inr b =>
      have et : Same step ask s (standIn t) := fun k => (e k).trans (safe t k)
      exact fun k => (((substitution ..).mp ok s _ et b) k).trans
        (sameWord step ask e (respond (standIn t) b) k)

namespace Ports

/-- Here, unlike in a general process, equality of the two words at
the responding state suffices even after an arbitrary prior history. -/
theorem reuse (R : Return) (ok : Preserves add ask (reply R)) {h k : H}
    (e : Same add ask h k) :
    TwoReadings.asRule add ask h (reply R h ()) (reply R k ()) := by
  have reusable : TwoReadings.reusable add ask h := by
    apply TwoReadings.reusableOfSwapOn add ask h (fun _ => True) trivial (by intros; trivial)
    intro t a b _
    rw [old, add_net, add_net, add_net, add_net]
    omega
  exact reusable _ _ ((substitution ..).mp ok h k e ())

/-- The rival passes a fictitious straight wiring to the responder. -/
def straight (h : H) : H := if wire h then add h quiet else h

theorem straight_same (h : H) : Same add ask h (straight h) := by
  rw [old, straight]
  split
  · rw [add_net]; exact (Int.add_zero _).symm
  · rfl

theorem straight_wire (h : H) : wire (straight h) = false := by
  unfold straight wire
  split <;> simp [add] at * <;> omega

theorem straight_uniform (R : Return) (h k : H) (e : Same add ask h k) :
    reply R (straight h) () = reply R (straight k) () := by
  have hv := (old ..).mp (straight_same h)
  have kv := (old ..).mp (straight_same k)
  have r : role (straight h) = role (straight k) :=
    congrArg sign (hv.symm.trans (((old ..).mp e).trans kv))
  unfold reply
  rw [routing, routing, r, straight_wire, straight_wire]

theorem rival (R : Return) (ok : Preserves add ask (reply R)) (h : H)
    (w : List (Event ⊕ Unit)) :
    Same add ask (w.foldl (extendStep add (run add (reply R))) h)
      (w.foldl (extendStep add (run add (fun x => reply R (straight x)))) h) :=
  replay ok straight straight_same (fun _ => Iff.rfl) w

/-- Suppress the return of physical port false, holding everything
else fixed in each mechanism. The rival always uses the straight route. -/
def cut (R : Return) : Return := fun c p => if p then R c p else []

theorem cut_separates {R : Return} {a b : Nat} (e : Opposing R a b) (ha : 0 < a)
    {h : H} (start : net h = a) (crossed : wire h = true) :
    role (run add (reply (cut R)) h ()) = some true ∧
    role (run add (fun x => reply (cut R) (straight x)) h ()) = none := by
  have r : role h = some true := by simp [role, start, sign, ha]
  have sr : role (straight h) = some true := by
    unfold role
    rw [← (old ..).mp (straight_same h)]
    exact r
  have actual : reply (cut R) h () = [] := by
    unfold reply
    rw [routing,r,crossed]
    rfl
  have other : reply (cut R) (straight h) () = R false true := by
    unfold reply
    rw [routing,sr,straight_wire]
    rfl
  constructor
  · unfold run
    rw [actual]
    exact r
  · change sign (net ((reply (cut R) (straight h) ()).foldl add h)) = none
    have fall : net (R false true) = -(a : Int) := e false true
    rw [sign_none, other, append_net, start, fall]
    omega

end Ports
end Organizing
