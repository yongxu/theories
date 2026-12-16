import RouteLabels

/-! The recorded relations concern marked events only.
Ambient comparisons at every unmarked event can be erased. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

variable {X Y : Type*} {R S : X → X → Prop} {T Q P B : Set X} {x y : X}

theorem same_route (h : ∀ a ∈ T, ∀ b ∈ T, R a b ↔ S a b)
    (i : Q ⊆ T) (L : List (Set X)) (m : ∀ Z ∈ L, Z ⊆ T)
    (n : x ∈ T) (k : y ∈ T) : Route R Q L x y ↔ Route S Q L x y := by
  induction L generalizing x with
  | nil => exact h _ n _ k
  | cons M L ih =>
    have j := m M List.mem_cons_self
    have w {t : X} := ih (x := t) (fun Z a => m Z (List.mem_cons_of_mem _ a))
    constructor
    · rintro ⟨b,u,⟨z,a,r,t⟩,l⟩
      exact ⟨b,u,⟨z,a,(h _ n _ (j a)).mp r,(h _ (j a) _ (i u)).mp t⟩,(w (i u)).mp l⟩
    rintro ⟨b,u,⟨z,a,r,t⟩,l⟩
    exact ⟨b,u,⟨z,a,(h _ n _ (j a)).mpr r,(h _ (j a) _ (i u)).mpr t⟩,(w (i u)).mpr l⟩

theorem same_earlier (h : ∀ a ∈ T, ∀ b ∈ T, R a b ↔ S a b)
    (i : Q ⊆ T) (L U : List (Set X)) (m : ∀ Z ∈ L, Z ⊆ T) (j : ∀ Z ∈ U, Z ⊆ T)
    (n : x ∈ T) (k : y ∈ T) : Earlier R Q L x U y ↔ Earlier S Q L x U y := by
  unfold Earlier
  apply exists_congr
  intro z
  exact and_congr_right fun a =>
    and_congr (same_route h i L m n (i a)) (not_congr (same_route h i U j k (i a)))

def tracks (Q P B : Set X) := Q ∪ P ∪ B

theorem same_tilt (h : ∀ a ∈ tracks Q P B, ∀ b ∈ tracks Q P B, R a b ↔ S a b) :
    OftenFirst R Q (Tilted R Q P B) ↔ OftenFirst S Q (Tilted S Q P B) := by
  have i : Q ⊆ tracks Q P B := fun _ a => Or.inl (Or.inl a)
  have j : P ⊆ tracks Q P B := fun _ a => Or.inl (Or.inr a)
  have k : B ⊆ tracks Q P B := fun _ a => Or.inr a
  unfold OftenFirst
  apply exists_congr
  intro z
  refine and_congr_right fun a => forall_congr' fun x => forall_congr' fun b => ?_
  refine imp_congr (h _ (i b) _ (i a)) (exists_congr fun y => and_congr_right fun c => ?_)
  refine and_congr (same_earlier h i [B,P] [B] ?_ ?_ (i b) (i c))
    (same_earlier h i [P,B] [P,B,P] ?_ ?_ (i c) (i b)) <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] <;> grind

theorem marked_change {f : X → Y} {D : Y → Y → Prop}
    (h : ∀ a ∈ tracks Q P B, ∀ b ∈ tracks Q P B, R a b ↔ D (f a) (f b)) :
    OftenFirst R Q (Tilted R Q P B) ↔
    OftenFirst D (f '' Q) (Tilted D (f '' Q) (f '' P) (f '' B)) :=
  (same_tilt (S := fun a b => D (f a) (f b)) h).trans
    (relabel (f := f) (fun _ _ => Iff.rfl))

end
end Radar.Radiation.Signal
