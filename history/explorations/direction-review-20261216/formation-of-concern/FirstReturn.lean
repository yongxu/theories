import ReturnPath

set_option autoImplicit false
namespace Concern.Reaction.OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w : Nat} {h h' k : Memory S} {r : Round edge x y}
  {rs : List (Round edge x y)}

def timely (o : S) (life : Nat) (trip : Trip edge x) :=
  trip.stop = o ∧ trip.ticks < life

instance (o : S) (life : Nat) (trip : Trip edge x) : Decidable (timely o life trip) := by
  unfold timely
  infer_instance

def FirstOnly (o : S) (life : Nat) (r : Round edge x y) :=
  timely o life r.first ∧ r.second.stop ≠ o

def SecondOnly (o : S) (life : Nat) (r : Round edge x y) :=
  timely o life r.second ∧ r.first.stop ≠ o

/-- Counts actual subsequent first-side timely deliveries, including
    rounds where both sides reached the collector. -/
def returns (o : S) (life : Nat) : List (Round edge x y) → Nat
  | [] => 0
  | a :: tail => (if timely o life a.first then 1 else 0) + returns o life tail

/-- Change the strength of each live delivery while keeping one trace per
    successful contact. No decay of a completed trace is assumed. -/
def supply (w : Nat) (o : S) (r : Round edge x y) : Pulses :=
  ⟨if r.first.stop = o then w+1 else 1, if r.second.stop = o then w+1 else 1⟩

def contest (w : Nat) (o : S) (r : Round edge x y) (h : Memory S) :=
  assay quiet (read x y h) zero (supply w o r) .live

abbrev Series (w : Nat) (o : S) (life : Nat) (rs : List (Round edge x y)) :=
  HistoryWith (contest w o) o life rs

theorem series_one : Series 1 o life rs h k ↔ History o life rs h k := Iff.rfl

theorem margin (w : Nat) (o : S) (r : Round edge x y) (h : Memory S) :
    diff (contest w o r h true) = diff (read x y h) + diff (supply w o r) := by
  simp [contest,quiet,assay,route,zero,pass,mix,diff]
  omega

theorem live_bound (w : Nat) (o : S) (r : Round edge x y) :
    -(w : Int) ≤ diff (supply w o r) ∧ diff (supply w o r) ≤ w := by
  simp only [supply,diff]
  split <;> split <;> omega

theorem training_diff (o : S) (r : Round edge x y) (h : Memory S) :
    diff (training o r h true) = diff (read x y h) + diff (delivered o r) :=
  margin 1 o r h

theorem gain_limits (o : S) (r : Round edge x y) :
    -1 ≤ diff (delivered o r) ∧ diff (delivered o r) ≤ 1 :=
  live_bound 1 o r

theorem write_first (ne : x ≠ y) (w : Write o life r.first h h') :
    diff (read x y h') = diff (read x y h) + if timely o life r.first then 1 else 0 := by
  rw [(writes_iff ..).1 w]
  by_cases ok : timely o life r.first
  · simp [ok, if_pos (show r.first.stop = o ∧ r.first.ticks < life from ok),
          read, evoke, pool,matchPair,mix,diff,ne]
    omega
  · simp [ok, if_neg (show ¬ (r.first.stop = o ∧ r.first.ticks < life) from ok)]

theorem write_second (ne : x ≠ y) (w : Write o life r.second h h') :
    diff (read x y h') = diff (read x y h) - if timely o life r.second then 1 else 0 := by
  rw [(writes_iff ..).1 w]
  by_cases ok : timely o life r.second
  · simp [ok, if_pos (show r.second.stop = o ∧ r.second.ticks < life from ok),
          read, evoke, pool,matchPair,mix,diff,Ne.symm ne]
    omega
  · simp [ok, if_neg (show ¬ (r.second.stop = o ∧ r.second.ticks < life) from ok)]

/-- Once the stored difference reaches w, even maximal adverse live use
    cannot cause a fresh opposing write. Equality still permits silence. -/
theorem above (ne : x ≠ y) (positive : 0 < w) (enough : (w : Int) ≤ diff (read x y h))
    (path : Series w o life rs h k) :
    diff (read x y k) = diff (read x y h) + returns o life rs := by
  induction path with
  | nil => simp [returns]
  | @cons r rs s mid last side step _ ih =>
    have change : diff (read x y mid) =
        diff (read x y s) + if timely o life r.first then 1 else 0 := by
      have lower := (live_bound w o r).1
      cases step with
      | first _ write => exact write_first (r := r) ne write
      | second won _ =>
        have neg := (right_iff ..).1 won
        rw [margin] at neg
        omega
      | silent stop =>
        have flat := (silent_iff ..).1 stop
        rw [margin] at flat
        have no : ¬ timely o life r.first := by
          intro ok
          have safe : 0 ≤ diff (supply w o r) := by
            simp [supply,ok.1,diff]
            split <;> omega
          omega
        simp [no]
    have next := ih (by rw [change]; split <;> omega)
    simp only [returns]
    rw [next,change]
    split <;> omega

theorem after_first (ne : x ≠ y) (lead : 0 < diff (read x y h))
    (done : History o life rs h h') :
    diff (read x y h') = diff (read x y h) + returns o life rs :=
  above ne (w := 1) (by decide) (by omega) done

/-- Given the outward and return routes, a completed history exists. No bound on scheduling delays is claimed. -/
theorem feasible_with (run : Round edge x y → Memory S → Bool → Pulses) (o : S) (life : Nat) (rs : List (Round edge x y)) (h : Memory S) :
    ∃ last, HistoryWith run o life rs h last := by
  induction rs generalizing h with
  | nil => exact ⟨h,.nil _⟩
  | cons r rs ih =>
    have enabled : ∃ side mid, ActWith run o life r h side mid := by
      by_cases hl : 0 < diff (run r h true)
      · exact ⟨_,_,.first ((left_iff ..).2 hl) ((writes_iff ..).2 rfl)⟩
      by_cases hr : diff (run r h true) < 0
      · exact ⟨_,_,.second ((right_iff ..).2 hr) ((writes_iff ..).2 rfl)⟩
      exact ⟨_,_,.silent ((silent_iff ..).2 (by omega))⟩
    obtain ⟨_,mid,ran⟩ := enabled
    obtain ⟨last,tail⟩ := ih mid
    exact ⟨last,.cons ran tail⟩

theorem feasible (o : S) (life : Nat) (rs : List (Round edge x y)) (h : Memory S) :
    ∃ last, History o life rs h last :=
  feasible_with (training o) o life rs h

end Concern.Reaction.OldUse
