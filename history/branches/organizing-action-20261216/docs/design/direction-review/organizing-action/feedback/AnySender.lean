import NoEnd

/-! Give the sender the entire hidden history if it can help.
The listener still gets live signs only, beginning with the visit. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

abbrev Sender := Bool → H → List Bool

def Exchange (m k n : Nat) (send : Sender) :=
  k ≤ n ∧
  (∀ h, size h ≤ m → ∀ b, (send b h).length = n ∧ outside (walk h (send b h)) = outside h) ∧
  ∃ read : Reader, Irrevocable read ∧
    ∀ h, size h ≤ m → ∀ b, read (voices h ((send b h).take k)) = some b

theorem stays (read : Reader) (fixed : Irrevocable read) (h : H) (xs : List Bool)
    (b : Bool) (k : Nat) (yes : read (voices h (xs.take k)) = some b) :
    read (voices h xs) = some b := by
  obtain ⟨w,eq⟩ := extends_voices h (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at eq
  rw [eq,fixed _ _ _ yes]

theorem limits {m k n : Nat} {send : Sender} (ok : Exchange m k n send) :
    n%2 = 0 ∧ 2*max 1 m ≤ n := by
  obtain ⟨h,mag⟩ := sizes m
  have small : size h ≤ m := by omega
  obtain ⟨_,paid,read,fixed,yes⟩ := ok
  have known (b : Bool) := stays read fixed h (send b h) b k (yes h small b)
  have tell : CanTell h h n := by
    refine ⟨send true h,send false h,(paid h small _).1,(paid h small _).1,
      (paid h small _).2,(paid h small _).2,?_⟩
    intro same
    have a := known true
    have b := known false
    rw [voices,same,← voices,b] at a
    contradiction
  have spent := (restored h n).mp tell
  rwa [mag] at spent

theorem one_start (h : H) (u v : List Bool) (len : u.length = v.length)
    (small : u.length ≤ size h) (read : Reader) (fixed : Irrevocable read)
    (a b : Bool) (left : read (voices h u) = some a) (right : read (voices h v) = some b) :
    a = b := by
  have le : v.length ≤ size h := by omega
  have x := boundary h u small
  have y := boundary h v le
  rw [voices,path,(trace_before h h u rfl small small).1,len,List.filterMap_append] at left
  rw [voices,path,(trace_before h h v rfl le le).1,List.filterMap_append] at right
  rw [len] at x
  by_cases p : port (walk h u) = none
  · rw [p] at left
    simp at left
    rw [fixed _ _ _ left] at right
    exact Option.some.inj right
  by_cases q : port (walk h v) = none
  · rw [q] at right
    simp at right
    rw [fixed _ _ _ right] at left
    exact (Option.some.inj left).symm
  have eq : port (walk h u) = port (walk h v) := by
    rcases Nat.eq_or_lt_of_le le with e|lt
    · exact (x.2 e p).trans (y.2 e q).symm
    · exact (x.1 lt).trans (y.1 lt).symm
  rw [eq,right] at left
  exact (Option.some.inj left).symm

theorem wait_for_difference {m k n : Nat} {send : Sender} (ok : Exchange m k n send) :
    m+1 ≤ k := by
  obtain ⟨h,mag⟩ := sizes m
  have small : size h ≤ m := by omega
  obtain ⟨le,paid,read,fixed,yes⟩ := ok
  have len (b : Bool) : ((send b h).take k).length = k := by
    rw [List.length_take,(paid h small b).1]; omega
  by_cases short : k ≤ m
  · have bad := one_start h _ _ ((len true).trans (len false).symm)
      (by rw [len]; omega) read fixed _ _ (yes h small true) (yes h small false)
    contradiction
  · omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
