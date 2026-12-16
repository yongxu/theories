import Cadence

/-! Read the learned trace by letting it become the last work itself.
The first three jobs still use the visitor's wire. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

theorem narrow (xs : List (Option Bool)) : size (trace xs) ≤ 1 := by
  suffices all : ∀ m, size m ≤ 1 → size (xs.foldl inscribe m) ≤ 1 from all [] (by decide)
  induction xs with
  | nil => exact fun _ e => e
  | cons o xs ih =>
    intro m one
    apply ih
    unfold size at *
    rw [inscribe,inject_outside,read_outside]
    rcases show outside m = 0 ∨ outside m = -1 ∨ outside m = 1 by omega with z|z|z <;>
      rw [z] <;> rcases o with _|(_|_) <;> decide

def beginWork (m : H) := inject m (if port m = none then single true else quiet)

def buildUp (m : H) : Nat → H
  | 0 => m
  | i+1 => write (buildUp m i)

def draft (w : Work) (xs : List (Option Bool)) :=
  buildUp (beginWork (trace xs)) (size w.u - 1)

theorem grows (m : H) (i : Nat) :
    (buildUp m i).length = m.length + i ∧ size (buildUp m i) = size m + i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [buildUp,write_size,ih.2]
    have e : (write (buildUp m i)).length = (buildUp m i).length + 1 := rfl
    omega

theorem write_sign (m : H) (live : port m ≠ none) :
    port (write m) = (port m).map (!·) := by
  rw [read_outside,Ne,sign_none] at live
  rw [write,read_outside,inject_outside,read_outside]
  by_cases p : 0 < outside m
  · rw [show sign (outside m) = some true by simp [sign,p]]
    change sign (-(outside m + 1)) = some false
    unfold sign; repeat' first | omega | split | rfl
  · rw [show sign (outside m) = some false by simp [sign,p,show outside m < 0 by omega]]
    change sign (-(outside m + -1)) = some true
    unfold sign; repeat' first | omega | split | rfl

theorem even_growth (m : H) (live : port m ≠ none) (j : Nat) :
    port (buildUp m (2*j)) = port m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : port (buildUp m (2*j)) ≠ none := by rw [ih]; exact live
    have e' : port (write (buildUp m (2*j))) ≠ none := by rw [Ne,silent,write_size]; omega
    rw [Nat.mul_succ,buildUp,buildUp,write_sign _ e',write_sign _ e,ih]
    cases port m <;> simp

theorem draft_cost (w : Work) (xs : List (Option Bool)) :
    (draft w xs).length = xs.length + size w.u ∧ size (draft w xs) = size w.u := by
  have len : (beginWork (trace xs)).length = (trace xs).length + 1 := rfl
  have t : (trace xs).length = xs.length := by simp [trace,one_per_beat]
  have one : size (beginWork (trace xs)) = 1 := by
    have f := narrow xs
    rw [beginWork]
    split
    next zero =>
      rw [read_outside,sign_none] at zero
      rw [size,inject_outside,zero]; rfl
    next live =>
      rw [silent] at live
      rw [(turn _).1]; omega
  have odd := w.odd
  rw [draft,(grows ..).1,(grows ..).2,len,one]
  omega

theorem draft_sign (w : Work) (h : H) (j : Nat) (le : j ≤ size h) (low : size h ≤ j+1)
    (d : H) : port (draft w (whole h j d)) = some (!wire d) := by
  have launch : port (beginWork (trace (whole h j d))) = some (!wire d) := by
    rw [beginWork,read_outside,inject_outside,read_outside,stored h j le low]
    cases wire d <;> rfl
  have odd := w.odd
  rw [draft,show size w.u - 1 = 2*(size w.u/2) by omega,
    even_growth _ (by rw [launch]; simp),launch]

def together (w : Work) (s : Desk) (d m : H) :=
  episode 0 false m (first 0 (wire d) w.u w.v s)

theorem directed (w : Work) (s : Desk) (ready : Ready s (size w.u)) (d m : H)
    (cross : Bool) (amount : size m = size w.u) :
    size (episode 0 cross m (first 0 (wire d) w.u w.v s)).ear =
      if port m = some (via cross (!wire d)) then 0 else 2 := by
  have odd := w.odd
  have live : port m ≠ none := by rw [Ne,silent]; omega
  obtain ⟨b,mark⟩ : ∃ b, port m = some b := by
    cases g : port m with
    | none => exact False.elim (live g)
    | some b => exact ⟨b,rfl⟩
  have e := before ready w.short 0 (wire d)
  change (outside (send cross _ m _)).natAbs = _
  rw [sent _ _ mark,first_balance ready w.positive w.inner w.short,e.1,amount,mark,
    held_when (by omega)]
  cases wire d <;> cases b <;> cases cross <;> simp [held,odd,via]

theorem first_use (w : Work) (s : Desk) (ready : Ready s (size w.u)) (d m : H)
    (amount : size m = size w.u) :
    size (together w s d m).ear = if port m = some (!wire d) then 0 else 2 :=
  directed w s ready d m false amount

end Organizing.Ports.Drafts.Feedback
