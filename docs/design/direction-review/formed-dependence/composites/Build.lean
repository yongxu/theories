import Two
import Mathlib.Data.Finset.Image

namespace Composite
open Finset

variable {G : Type*} [Group G] [DecidableEq G]

theorem disjoint_flip (s : State G) {x y z : G} (l : x ≠ z) (r : y ≠ z) :
    step (flip z s) x y = flip z (step s x y) := by
  have e : enabled (flip z s) x y ↔ enabled s x y := by
    rw [enabled,other _ l,other _ r,enabled]
  by_cases h : enabled s x y
  · rw [step,if_pos (e.mpr h),step,if_pos h,interchange]
  · rw [step,if_neg (mt e.mp h),step,if_neg h]

namespace Two
variable (d : Two G)

def seed : State G := {d.a,d.b}
def mark (i : Nat) := d.r^(i+2)
def home (P : Finset Nat) := d.seed ∪ P.image d.mark

/-- The only names used are words in the two seed operations. -/
def build : Nat → Script G
  | 0 => [(d.b,d.a)]
  | k+1 => build k ++ [(d.r,d.f (k+1))]

def stage (P : Finset Nat) (k : Nat) := run (d.home P) (d.build k)

omit [DecidableEq G] in
theorem length (k : Nat) : (d.build k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [build,ih]

@[simp] theorem empty : d.home ∅ = d.seed := by simp [home]

variable {d} (fr : d.Free)
include fr

omit [DecidableEq G] in
theorem Free.mark_inj : Function.Injective d.mark := by
  intro i j h
  exact Nat.add_right_cancel (fr h)

theorem Free.far {P : Finset Nat} (i : Nat) : d.f i ∉ P.image d.mark := by
  intro h
  obtain ⟨j,_,q⟩ := mem_image.mp h
  exact fr.separate i (j+2) q.symm

theorem Free.anchors (P : Finset Nat) (i : Nat) :
    d.f i ∈ d.home P ↔ i ≤ 1 := by
  have x : d.f i = d.a ↔ i = 0 := by
    rw [← d.zero]
    exact ⟨fun h => Classical.byContradiction fun n => fr.diff n h,by rintro rfl; rfl⟩
  have y : d.f i = d.b ↔ i = 1 := by
    rw [← d.one]
    exact ⟨fun h => Classical.byContradiction fun n => fr.diff n h,by rintro rfl; rfl⟩
  rw [home,mem_union,or_iff_left (fr.far i),seed,mem_insert,mem_singleton,x,y]
  omega

theorem Free.no_rotation (P : Finset Nat) : d.r ∉ d.home P := by
  have a : d.a ≠ d.r := by simpa only [zero,pow_one] using fr.separate 0 1
  have b : d.b ≠ d.r := by simpa only [one,pow_one] using fr.separate 1 1
  simp only [home,seed,mem_union,mem_insert,mem_singleton]
  rintro ((e|e)|h)
  · exact a e.symm
  · exact b e.symm
  · obtain ⟨j,_,q⟩ := mem_image.mp h
    have := fr (show d.r^(j+2) = d.r^1 by rw [pow_one]; exact q)
    omega

theorem Free.read (P : Finset Nat) (i : Nat) :
    d.mark i ∈ d.home P ↔ i ∈ P := by
  have a : d.a ≠ d.mark i := by simpa only [zero,mark] using fr.separate 0 (i+2)
  have b : d.b ≠ d.mark i := by simpa only [one,mark] using fr.separate 1 (i+2)
  simp only [home,seed,mem_union,mem_insert,mem_singleton,a.symm,b.symm,false_or]
  exact ⟨fun h => by obtain ⟨j,m,e⟩ := mem_image.mp h; exact fr.mark_inj e ▸ m,
    fun h => mem_image_of_mem _ h⟩

theorem Free.ready (P : Finset Nat) (k : Nat) :
    Live (d.home P) (d.build k) ∧ d.r ∈ d.stage P k ∧
    (∀ i, d.f i ∈ d.stage P k ↔ i ≤ k+1) ∧
    (∀ i, d.mark i ∈ d.stage P k ↔ i ∈ P) := by
  induction k with
  | zero =>
    have h : enabled (d.home P) d.b d.a :=
      ⟨by simp [home,seed],by simp [home,seed],fr.wake⟩
    have a : d.stage P 0 = insert d.r (d.home P) := by
      rw [stage,build,run,run,step,if_pos h]
      change flip d.r _ = _
      rw [flip,if_neg (fr.no_rotation P)]
    refine ⟨⟨h,trivial⟩,a.symm ▸ mem_insert_self _ _,?_,?_⟩
    · intro i
      have ne : d.f i ≠ d.r := by simpa using fr.separate i 1
      rw [a,mem_insert,fr.anchors,or_iff_right ne]
    · intro i
      have ne : d.mark i ≠ d.r := by
        intro e
        have := fr (show d.r^(i+2) = d.r^1 by rw [pow_one]; exact e)
        omega
      rw [a,mem_insert,fr.read,or_iff_right ne]
  | succ k ih =>
    obtain ⟨l,r,f,m⟩ := ih
    have h : enabled (d.stage P k) d.r (d.f (k+1)) :=
      ⟨r,(f _).mpr le_rfl,fr.clash _⟩
    have z : d.f (k+2) ∉ d.stage P k := mt (f _).mp (by omega)
    have a : d.stage P (k+1) = insert (d.f (k+2)) (d.stage P k) := by
      rw [stage,build,append,run,run]
      change step (d.stage P k) _ _ = _
      rw [step,if_pos h,forward,flip,if_neg z]
    rw [a]
    refine ⟨?_,mem_insert_of_mem r,?_,?_⟩
    · rw [build,live_append]; exact ⟨l,h,trivial⟩
    · intro i
      rw [mem_insert,f]
      constructor
      · rintro (e|e)
        · by_contra bad; exact fr.diff (by omega) e
        · omega
      · intro p
        by_cases eq : i = k+2
        · left; rw [eq]
        · right; omega
    · intro i
      rw [mem_insert,m,mark,or_iff_right (fr.separate (k+2) (i+2)).symm]

end Two
end Composite
