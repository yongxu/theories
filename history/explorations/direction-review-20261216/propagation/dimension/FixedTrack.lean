import SmallerClock

/-! One and the same five-dimensional history has
four-dimensional explanations for every finite initial experiment. -/
namespace Relay.TrackPlan
noncomputable section
open Filter Lattice Set Radar

namespace Catalog
variable (C : Catalog Sites)

def slow := C.layout four (C.sizes halves) 0
def fast (m : ℕ) := C.layout halves (C.sizes four) m

theorem high : C.slow.Shape 4 four :=
  C.shape four distinct_four full_four _ _

theorem low (m : ℕ) : (C.fast m).Shape 3 halves :=
  C.shape halves halves_injective halves_full _ _

theorem unchanged (m : ℕ) :
    C.layout four (C.sizes halves) m = C.slow := by
  have cut (k : ℕ) : shared (C.sizes four) (C.sizes halves) k = C.sizes four := by
    funext i
    have small : C.sizes halves i ≤ C.sizes four i := Nat.ceil_mono (halves_le _)
    simp [shared,max_eq_left small]
  rw [slow,layout,layout,cut,cut]

theorem replicate (F : Finset Sites) (N : ℕ) :
    ∃ m ≥ N, (C.fast m).SameData C.slow F N := by
  obtain ⟨m,le,same,h⟩ := C.same (C.sizes halves) (C.sizes four) F N
  refine ⟨m,le,?_⟩
  rw [← C.unchanged m]
  exact ⟨C.all,C.all,h,fun w i z t => same w i z (t.trans le),
    fun x y _ a => same.table x y (a.trans le)⟩

end Catalog
end
end Relay.TrackPlan
