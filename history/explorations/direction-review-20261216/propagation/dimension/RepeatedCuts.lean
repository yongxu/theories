import RepeatLimit
import WitnessMap

/-! The whole incidence table uses a single set of labels. It
recurs at every sufficiently large scale exactly if it recurs
at unboundedly many scales. Entries are separate protocol tests. -/
namespace Radar.CausalCuts
noncomputable section
open Filter Set
variable {X I : Type*}

def Table (P : X → X → ℕ → Prop) (p : I → X) (y z : Set I → X) (m : ℕ) :=
  ∀ A : Set I, ∀ i, (P (p i) (y A) m ↔ i ∈ A) ∧ (P (z A) (p i) m ↔ i ∈ A)

def Recurs (P : X → X → ℕ → Prop) (I : Type*) :=
  ∃ (p : I → X) (y z : Set I → X), ∃ᶠ m in atTop, Table P p y z m

def Persists (P : X → X → ℕ → Prop) (I : Type*) :=
  ∃ (p : I → X) (y z : Set I → X), ∀ᶠ m in atTop, Table P p y z m

variable {R : X → X → Prop} {P : X → X → ℕ → Prop}
  (occurs : ∀ u v, R u v ↔ ∃ m : ℕ, 0 < m ∧ P u v m)
  (again : ∀ u v, R u v → ∀ᶠ m in atTop, P u v m)
include occurs again

theorem settles (u v : X) : ∀ᶠ m in atTop, P u v m ↔ R u v := by
  by_cases h : R u v
  · filter_upwards [again _ _ h] with m t using iff_of_true t h
  filter_upwards [eventually_gt_atTop 0] with m i using iff_of_false
    (fun t => h ((occurs _ _).mpr ⟨m,i,t⟩)) h

theorem common [Finite I] (p : I → X) (y z : Set I → X) :
    ∀ᶠ m in atTop, Table P p y z m ↔
    (∀ A : Set I, ∀ i, (R (p i) (y A) ↔ i ∈ A) ∧ (R (z A) (p i) ↔ i ∈ A)) := by
  classical
  have a : ∀ᶠ m in atTop, ∀ A : Set I, ∀ i, (P (p i) (y A) m ↔ R (p i) (y A)) ∧
      (P (z A) (p i) m ↔ R (z A) (p i)) := by
    simp only [eventually_all]
    exact fun _ _ => (settles occurs again _ _).and (settles occurs again _ _)
  filter_upwards [a] with m t
  exact forall_congr' fun A => forall_congr' fun i =>
    and_congr (iff_congr (t A i).1 Iff.rfl) (iff_congr (t A i).2 Iff.rfl)

theorem fixed [Finite I] (p : I → X) (y z : Set I → X) :
    (∃ᶠ m in atTop, Table P p y z m) ↔ ∀ᶠ m in atTop, Table P p y z m := by
  refine ⟨fun h => ?_,fun h => h.frequently⟩
  have k := common occurs again p y z
  obtain ⟨_,a,b⟩ := (h.and_eventually k).exists
  exact k.mono (fun _ t => t.mpr (b.mp a))

theorem table_iff [Finite I] :
    (Recurs P I ↔ Allows R I) ∧ (Allows R I ↔ Persists P I) := by
  have r : Recurs P I → Allows R I := by
    rintro ⟨p,y,z,t⟩
    obtain ⟨_,a,b⟩ := (t.and_eventually (common occurs again p y z)).exists
    exact ⟨p,fun A => ⟨⟨y A,fun i => (b.mp a A i).1⟩,⟨z A,fun i => (b.mp a A i).2⟩⟩⟩
  have l : Allows R I → Persists P I := by
    rintro ⟨p,h⟩
    choose y a using fun A => (h A).1
    choose z b using fun A => (h A).2
    exact ⟨p,y,z,(common occurs again p y z).mono
      (fun _ t => t.mpr fun A i => ⟨a A i,b A i⟩)⟩
  have a : Persists P I → Recurs P I := fun ⟨p,y,z,t⟩ => ⟨p,y,z,t.frequently⟩
  exact ⟨⟨r,a ∘ l⟩,⟨l,r ∘ a⟩⟩

end
end Radar.CausalCuts
