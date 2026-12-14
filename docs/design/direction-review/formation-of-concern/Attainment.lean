import FirstReturn

set_option autoImplicit false
namespace Concern.Reaction.OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life : Nat} {h h' : Memory S} {r : Round edge x y}
  {rs : List (Round edge x y)}

instance (o : S) (life : Nat) (r : Round edge x y) : Decidable (FirstOnly o life r) := by
  unfold FirstOnly
  infer_instance
instance (o : S) (life : Nat) (r : Round edge x y) : Decidable (SecondOnly o life r) := by
  unfold SecondOnly
  infer_instance

/-- A statistic purely on the outward flights, without the choices or
    the memory states. Wait until a sole delivery also has time to return.
    If the other side gets there first the positive part stays zero. -/
def earned (o : S) (life : Nat) : List (Round edge x y) → Nat
  | [] => 0
  | a :: tail =>
    if FirstOnly o life a then 1 + returns o life tail
    else if SecondOnly o life a then 0 else earned o life tail

theorem below_zero (ne : x ≠ y) (neg : diff (read x y h) < 0)
    (done : History o life rs h h') : diff (read x y h') < 0 := by
  induction done with
  | nil => exact neg
  | @cons r _ s _ _ _ step _ ih =>
    apply ih
    cases step with
    | first won _ =>
      have pos := (left_iff ..).1 won
      rw [training_diff] at pos
      have high := (gain_limits o r).2
      omega
    | second _ w =>
      rw [write_second (r := r) ne w]
      split <;> omega
    | silent => exact neg

theorem start {side : Option Bool} (ne : x ≠ y) (flat : diff (read x y h) = 0)
    (step : Act o life r h side h') :
    diff (read x y h') =
      if FirstOnly o life r then 1 else if SecondOnly o life r then -1 else 0 := by
  cases step with
  | first won w =>
    have pos := (left_iff ..).1 won
    rw [training_diff,flat] at pos
    have success : r.first.stop = o ∧ r.second.stop ≠ o := by
      simp only [delivered,diff] at pos
      split at pos <;> split at pos <;> simp_all
    rw [write_first (r := r) ne w,flat]
    simp [FirstOnly,SecondOnly,success]
  | second won w =>
    have neg := (right_iff ..).1 won
    rw [training_diff,flat] at neg
    have success : r.first.stop ≠ o ∧ r.second.stop = o := by
      simp only [delivered,diff] at neg
      split at neg <;> split at neg <;> simp_all
    rw [write_second (r := r) ne w,flat]
    simp [FirstOnly,SecondOnly,success]
    split <;> rfl
  | silent stop =>
    have eq := (invariant stop).1
    rw [training_diff,flat] at eq
    have tie : (r.first.stop = o ↔ r.second.stop = o) := by
      simp only [delivered,diff,zero] at eq
      split at eq <;> split at eq <;> simp_all
    have neither : ¬ FirstOnly o life r := fun h => h.2 (tie.mp h.1.1)
    have nor : ¬ SecondOnly o life r := fun h => h.2 (tie.mpr h.1.1)
    simp [neither,nor,flat]

theorem earned_eq (ne : x ≠ y) (flat : diff (read x y h) = 0)
    (done : History o life rs h h') :
    (diff (read x y h')).toNat = earned o life rs := by
  induction done with
  | nil => simp [flat,earned]
  | @cons r rs s mid last side step rest ih =>
    have delta := start ne flat step
    simp only [earned]
    by_cases first : FirstOnly o life r
    · rw [if_pos first] at delta ⊢
      have forward := after_first ne (by omega : 0 < diff (read x y mid)) rest
      omega
    · rw [if_neg first] at delta ⊢
      by_cases second : SecondOnly o life r
      · rw [if_pos second] at delta ⊢
        have negative := below_zero ne (by omega : diff (read x y mid) < 0) rest
        omega
      · rw [if_neg second] at delta ⊢
        exact ih delta

/-- Old use is now reversed with one unit of disadvantage. Both means
    remain available. The old collector itself is still valued normally. -/
def adverse : Pulses := ⟨1,2⟩

theorem adverse_iff (ne : x ≠ y) (done : History o life rs [] h') :
    Tracks (assay quiet (read x y h') zero adverse) .live ↔
      2 ≤ earned o life rs := by
  have amount := earned_eq ne rfl done
  refine (tracks_iff ..).trans ?_
  simp only [quiet,pass,mix,diff,adverse,zero] at *
  omega

/-- Here the old benefit becomes unavailable to either route. -/
theorem severed_iff (ne : x ≠ y) (done : History o life rs [] h') :
    Tracks (assay quiet (read x y h') zero zero) .live ↔
      1 ≤ earned o life rs := by
  have amount := earned_eq ne rfl done
  refine (tracks_iff ..).trans ?_
  simp only [quiet,pass,mix,diff,zero] at *
  omega

end Concern.Reaction.OldUse
