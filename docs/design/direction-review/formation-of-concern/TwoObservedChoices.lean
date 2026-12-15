import Choice

/-! A test of fixed comparisons, not an attribution of inner purpose.
One strict rejection can constrain trials with no rejection evidence.
The two alternatives must really be available on each trial. -/
set_option autoImplicit false
namespace Concern.Comparisons
universe u v
variable {I : Type u} {Z : Type v}

def trial (pick : I → Bool) (strict : I → Prop) (i : I) : Record (I × Bool) where
  offered x := x.1 = i
  picked x := x = (i,pick i)
  rejected x := strict i ∧ x = (i,!pick i)
  somePick := ⟨_,rfl⟩
  pickOffered := by rintro _ rfl; rfl
  rejectOffered := by rintro _ ⟨_,rfl⟩; rfl

def log (pick : I → Bool) (strict : I → Prop) : History (I × Bool) :=
  fun o => ∃ i, o = trial pick strict i

/-- What was rejected must never be picked under the same description.
Only the two actual images must coincide across menus. No injectivity of
the description is assumed. The acceptance of an action alone records no
claim about a foregone action. -/
theorem consistent_iff (view : I × Bool → Z) (pick : I → Bool) (strict : I → Prop)
    (same : ∀ i j a, ∃ b, view (j,b) = view (i,a)) :
    Fits view (log pick strict) ↔
      ∀ i, strict i → ∀ j, view (i,!pick i) ≠ view (j,pick j) := by
  constructor
  · intro fit i hi j e
    obtain ⟨b,hb⟩ := same i j (pick i)
    apply (fits_iff ..).mp fit
    refine ⟨trial pick strict i,⟨i,rfl⟩,(i,pick i),(i,!pick i),rfl,⟨hi,rfl⟩,?_⟩
    rw [e,← hb]
    exact .step (.here _) (show log pick strict (trial pick strict j) from ⟨j,rfl⟩)
      (show (trial pick strict j).picked (j,pick j) from rfl)
      (show (trial pick strict j).offered (j,b) from rfl)
  · intro no
    let top := fun z => ∃ i, z = view (i,pick i)
    refine ⟨fun x y => top y → top x, ⟨fun _ h => h, fun h k w => h (k w)⟩, ?_⟩
    rintro o ⟨i,rfl⟩
    constructor
    · rintro _ rfl _ _ _
      exact ⟨i,rfl⟩
    · rintro _ ⟨hi,rfl⟩ best
      obtain ⟨j,eq⟩ := best (i,pick i) rfl ⟨i,rfl⟩
      exact no i hi j eq

end Concern.Comparisons
