import AllLive
import Visitors

/-! Establish the short-visit exceptions without assuming that
any two visits have the same duration. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem after_cut {p : Plan} {h : H} {b : Bool} {read : Reader} {a : Nat}
    (stable : Irrevocable read) (yes : read (voices h (run h (cut a p))) = some b) :
    read (voices h (run h p)) = some b := by
  obtain ⟨u,split⟩ := prefix_cut a h p
  obtain ⟨w,eq⟩ := extends_voices h (run h (cut a p)) u
  rw [split,eq,stable _ _ _ yes]

theorem empty_reply (r : Reader) (fixed : Irrevocable r) (xs ys : List Bool)
    (a : r xs = some true) (b : r ys = some false) : xs ≠ [] := by
  intro bad
  rw [bad] at a
  have wrong := fixed _ ys _ a
  rw [List.nil_append,b] at wrong; contradiction

theorem short_visits {m a t : Nat} {p : Bool → Plan} (ok : Serial m a t p) :
    1 ≤ a ∧ 2 ≤ t ∧ (0 < m → 4 ≤ t) := by
  obtain ⟨_,paid,read,fixed,yes⟩ := ok
  have sm : size [] ≤ m := Nat.zero_le _
  have first := empty_reply read fixed _ _ (yes [] sm true) (yes [] sm false)
  have onTime : 1 ≤ a := by
    by_cases h : 1 ≤ a
    · exact h
    · rw [show a = 0 by omega] at first; exact (first rfl).elim
  have good (h : H) (small : size h ≤ m) (b : Bool) :=
    after_cut fixed (yes h small b)
  have on := empty_reply read fixed _ _ (good [] sm true) (good [] sm false)
  have live : (run [] (p true)).length ≠ 0 := by
    intro z
    rw [List.eq_nil_of_length_eq_zero z] at on
    exact on rfl
  obtain ⟨time,back⟩ := paid [] sm true
  unfold elapsed at time
  have same : size (walk [] (run [] (p true))) = size [] := by rw [size,back]; rfl
  have even := (OneLook.range [] false (run [] (p true))).2
  unfold walk at same
  refine ⟨onTime,by omega,?_⟩
  intro pos
  by_cases long : 4 ≤ t
  · exact long
  obtain ⟨b,start⟩ := two_at_zero _ (by omega : (run [] (p true)).length = 2) back
  have positive := good [] sm true
  rw [start] at positive
  have negative := good (mark b) (by rw [mark_size]; omega) false
  obtain ⟨v,eq⟩ := starts_live _ _ (mark_sign b) (run (mark b) (p false))
  rw [eq,show b::v = [b]++v from rfl,fixed _ _ _ positive] at negative
  contradiction

theorem one_clock_bound {m a t : Nat} {p : Bool → Plan} (ok : Serial m a t p) :
    a ≤ t ∧ 2*m+1 ≤ a ∧ 2 ≤ t ∧ 3*m ≤ t ∧ (0 < m → 4 ≤ t) := by
  obtain ⟨one,two,four⟩ := short_visits ok
  obtain ⟨le,paid,read,fixed,yes⟩ := ok
  by_cases pos : 0 < m
  · have early := (serial_cost _ a p pos read fixed yes).1
    have late := serial_cost m t p pos read fixed (by
      intro h sm b
      rw [finished h _ _ (paid h sm b).1]
      exact after_cut fixed (yes h sm b))
    refine ⟨le,early,two,late.2 ?_,four⟩
    intro h sm b
    rw [finished h _ _ (paid h sm b).1,(paid h sm b).2]
  · exact ⟨le,by omega,two,by omega,four⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
