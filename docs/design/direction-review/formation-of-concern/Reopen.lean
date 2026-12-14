import ContactSites
import OneReturn
import Exclusive

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag j m : Nat} {r a b : Round edge x y}
  {h : Memory S} {prev : List Nat}

/-- In a shared future, the book and the occupancy at every remaining
    recovery time suffice. Older returns are causally inaccessible. -/
theorem same_future {s t : State S} (book : s.book = t.book)
    (recent : ∀ l ≤ lag, load l s.busy = load l t.busy) (rs : List (Round edge x y)) :
    (play n lag o life w s rs).book = (play n lag o life w t rs).book := by
  induction rs generalizing s t with
  | nil => exact book
  | cons r rs ih =>
    apply ih (s := tick n lag o life w s r) (t := tick n lag o life w t r)
    · simp only [tick,post,book,free,recent lag (Nat.le_refl _)]
    · intro l bound
      cases l with
      | zero => simp [load]
      | succ l =>
        have pop (v : Nat) (p : List Nat) : load (l+1) (v::p) = v + load l p := by
          simp [load]
        simp only [tick,post,pop,free,book,recent lag (Nat.le_refl _),recent l (by omega)]

/-- Read the actual frames and marks of a play, updating the book between
    frames. No external list of demands or residuals is supplied. -/
def observe (n lag : Nat) (o : S) (life w : Nat) (s : State S) :
    List (Round edge x y) → List Frame × List Pulses
  | [] => ([],[])
  | r::rs =>
    let p := frame o life w r s.book
    let z := leftOver p.pulses (min (free n lag s.busy) (demand p.pulses))
    let rest := observe n lag o life w (tick n lag o life w s r) rs
    (p::rest.1,z::rest.2)

theorem observed (s : State S) (rs : List (Round edge x y)) :
    let log := observe n lag o life w s rs
    Course n lag s.busy log.1 log.2 := by
  induction rs generalizing s with
  | nil => exact .stop _
  | cons r rs ih =>
    simp only [observe]
    exact .next (early_iff.mpr ⟨rfl,rfl⟩) (ih (tick n lag o life w s r))

theorem actual_windows (s : State S) (live : load lag s.busy ≤ n)
    (rs : List (Round edge x y)) :
    let log := observe n lag o life w s rs
    OldAccess log.1 log.2 ↔ FitsWindows n lag s.busy log.1 :=
  window_iff live (observed s rs)

theorem old_when_fit (s : State S) (rs : List (Round edge x y))
    (fits : FitsWindows n lag s.busy (observe n lag o life w s rs).1) :
    Series w o life rs s.book (play n lag o life w s rs).book := by
  induction rs generalizing s with
  | nil => exact .nil _
  | cons r rs ih =>
    simp only [observe] at fits
    obtain ⟨room,later⟩ := windows_cons.mp fits
    let p := frame o life w r s.book
    have cap : demand p.pulses ≤ free n lag s.busy := by unfold p free; omega
    have e : Early (free n lag s.busy) p.pulses (demand p.pulses)
        (leftOver p.pulses (demand p.pulses)) := early_iff.mpr ⟨(Nat.min_eq_right cap).symm,rfl⟩
    obtain ⟨side,step⟩ := old_step (life := life) (r := r) (w := w) (o := o) (h := s.book) e cap
    have eq : tick n lag o life w s r =
        post o life w r s (demand p.pulses) (leftOver p.pulses (demand p.pulses)) := by
      change post _ _ _ _ _ (min _ (demand p.pulses)) (leftOver p.pulses (min _ (demand p.pulses))) = _
      rw [Nat.min_eq_right cap]
    have next := ih (tick n lag o life w s r)
    rw [eq] at next later
    simp only [play,List.foldl_cons,eq]
    exact .cons step (next later)

end Concern.Reaction.Window
