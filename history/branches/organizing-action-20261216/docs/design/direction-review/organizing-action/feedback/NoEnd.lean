import ReadBy

/-! Two deadlines for one exchange. The reader may know the answer
while the sender is still restoring the original balance. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem extends_voices (h : H) (u v : List Bool) :
    ∃ w : List Bool, voices h (u++v) = voices h u ++ w := by
  obtain ⟨w,eq⟩ := extends_path h u v
  refine ⟨w.filterMap id,?_⟩
  rw [voices,voices,eq,List.filterMap_append]

def ByBeat (m k n : Nat) (encode : Bool → List Bool) :=
  k ≤ n ∧ (∀ b, (encode b).length = n) ∧
  (∀ h, size h ≤ m → ∀ b, outside (walk h (encode b)) = outside h) ∧
  Readable m (fun b => (encode b).take k)

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
