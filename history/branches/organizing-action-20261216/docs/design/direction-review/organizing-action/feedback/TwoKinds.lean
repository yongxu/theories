import Climb

/-! The first live sign either agrees with the message and is
followed by a full alternation, or disagrees and a repeat arrives. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem extends_path (h : H) (u v : List Bool) :
    ∃ w : Log, path h (u++v) = path h u ++ w := by
  cases v with
  | nil => exact ⟨[],by simp⟩
  | cons b xs =>
    refine ⟨path (hit (walk h u) b) xs,?_⟩
    rw [path_append,path_cons,show path h u = front h u ++ [port (walk h u)] from rfl,List.append_assoc]; rfl

theorem path_size (h : H) (xs : List Bool) :
    (path h xs).length = xs.length + 1 := by rw [path,List.length_append,front_size]; rfl

theorem entire (h : H) (xs : List Bool) :
    (voices h xs).length = xs.length+1 ↔ none ∉ path h xs := by
  rw [voices,← path_size,full_length]

theorem alternating (h : H) (xs : List Bool) (all_live : none ∉ path h xs) :
    listen none (voices h xs) = none := by
  apply (hears ..).mpr
  intro yes
  obtain ⟨u,v,rfl,_,z⟩ := reaches _ _ yes
  obtain ⟨w,eq⟩ := extends_path h u v
  rw [eq,path] at all_live
  have at_end : port (walk h u) = none := by rw [read_outside,z]; rfl
  exact all_live (List.mem_append_left _ (List.mem_append_right _ (by simp [at_end])))

theorem short (h : H) (xs : List Bool) (again : listen none (voices h xs) ≠ none) :
    (voices h xs).length ≤ xs.length := by
  have ne := mt (entire h xs).mp (mt (alternating h xs) again)
  have le := List.length_filterMap_le id (path h xs)
  rw [path_size] at le
  change (voices h xs).length ≤ xs.length+1 at le
  omega

theorem away (h : H) (b : Bool) (on : port h = some b) : port (hit h b) = some (!b) := by
  rw [read_outside] at on
  rw [read_outside,hit_outside]
  unfold sign at *
  split at on
  · cases on; simp; repeat' first | omega | split | rfl
  · split at on
    · cases on; simp; omega
    · contradiction

theorem pass (h : H) (b : Bool) (on : port h = some b) (xs : List Bool) :
    none ∉ path h (b::b::xs) ↔ none ∉ path h xs := by
  rw [path_cons,path_cons,on,away h b on,eq_path (OneLook.double h b)]
  simp

theorem climb_live (b : Bool) (v : List Bool) (h : H) (on : port h = some b) : ∀ m,
    none ∉ path h (climb b m ++ v) ↔ none ∉ path h (alternate b m ++ v)
  | 0 => Iff.rfl
  | 1 => pass h b on (b::v)
  | m+2 => by
    have next := away (hit h b) (!b) (away h b on)
    rw [Bool.not_not] at next
    simp only [climb,alternate,Bool.not_not,List.cons_append]
    rw [pass h b on,path_cons,path_cons,path_cons,path_cons,on,away h b on]
    simpa using climb_live b v _ next m

theorem reflect_live (h : H) (b : Bool) (m : Nat) (on : port h = some b) :
    none ∉ path h (reflect m b) := by
  have no : none ∉ path h (alternate b m) := fun r => ((gap ..).mp r).2 on
  rw [reflect,path_append,reverse_path h _ _ rfl,List.mem_append,List.mem_reverse]
  exact fun bad => bad.elim (fun x => no (List.mem_append_left _ x)) no

theorem agrees (h : H) (b : Bool) (m : Nat) (on : port h = some b) :
    none ∉ path h (code m b) :=
  (climb_live b _ _ on m).mpr (reflect_live h b m on)

theorem disagrees (h : H) (b : Bool) (m : Nat) (off : port h ≠ some b)
    (small : size h ≤ m) (pos : 0 < m) :
    listen none (voices h (lead m b)) ≠ none := by
  have opposite : outside h = -moveBy b (size h) := by
    rw [read_outside] at off
    unfold sign at off; unfold moveBy size
    cases b <;> simp at * <;> repeat' first | omega | split at off | contradiction | simp at off
  rw [Ne,hears,opposite]
  exact fun no => no (covered b m _ pos small)

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
