import ReturnTrigger
import Mathlib.Data.List.Induction

/-! Allow signals to visit any of the three tracks in any order.
Before the first neutral return, visits can only alternate between
the charged and observer tracks, up to consecutive repetitions. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

variable {X : Type*} {R : X → X → Prop} {Q P B : Set X} {x y z : X}
  {L : List (Set X)}

def Visits (R : X → X → Prop) : List (Set X) → X → X → Prop
  | [], x, y => R x y
  | M::L, x, y => ∃ z ∈ M, R x z ∧ Visits R L z y

def BinaryPath (R : X → X → Prop) (Q P : Set X) (L : List (Set X)) :=
  ∃ n : ℕ, ∀ x ∈ Q, ∀ y ∈ Q, Visits R L x y ↔ Route R Q (List.replicate n P) x y

def ItineraryAt (R : X → X → Prop) (Q P B : Set X) (x y : X) :=
  ∃ L, (∀ M ∈ L, M = Q ∨ M = P ∨ M = B) ∧ y ∈ Q ∧ Visits R L x y ∧
    ∀ z ∈ Q, Visits R L x z → R y z

variable (chain : ∀ {u v w : X}, R u v → R v w → R u w)

include chain

theorem transit (h : R x y) (a : Visits R L y z) : Visits R L x z := by
  cases L with
  | nil => exact chain h a
  | cons M L =>
    obtain ⟨u,j,k,m⟩ := a
    exact ⟨u,j,chain h k,m⟩

theorem reaches_end (a : Visits R L x y) : R x y := by
  induction L generalizing x with
  | nil => exact a
  | cons M L ih =>
    obtain ⟨_,_,h,u⟩ := a
    exact chain h (ih u)

theorem stops_at (b : B ∈ L) (a : Visits R L x y) : Via R B x y := by
  induction L generalizing x with
  | nil => simp at b
  | cons M L ih =>
    obtain ⟨z,i,h,u⟩ := a
    rcases List.mem_cons.mp b with rfl|b
    · exact ⟨z,i,h,reaches_end chain u⟩
    obtain ⟨w,j,k,m⟩ := ih b u
    exact ⟨w,j,chain h k,m⟩

theorem repeat_stop (rr : ∀ z ∈ P, R z z) :
    Visits R (P::P::L) x y ↔ Visits R (P::L) x y := by
  constructor
  · rintro ⟨z,_,h,v⟩
    exact transit chain h v
  rintro ⟨z,i,h,v⟩
  exact ⟨z,i,h,z,i,rr _ i,v⟩

theorem BinaryPath.home (rr : ∀ z ∈ Q, R z z) (h : BinaryPath R Q P L) :
    BinaryPath R Q P (Q::L) := by
  obtain ⟨n,v⟩ := h
  refine ⟨n,fun x i y j => ?_⟩
  rw [← v x i y j]
  constructor
  · rintro ⟨z,_,u,b⟩
    exact transit chain u b
  exact fun b => ⟨x,i,rr x i,b⟩

omit chain in
theorem BinaryPath.step (h : BinaryPath R Q P L) : BinaryPath R Q P (P::Q::L) := by
  obtain ⟨n,v⟩ := h
  refine ⟨n+1,fun x i y j => ?_⟩
  rw [List.replicate_succ]
  constructor
  · rintro ⟨z,k,b,w,l,c,t⟩
    exact ⟨w,l,⟨z,k,b,c⟩,(v w l y j).mp t⟩
  rintro ⟨w,l,⟨z,k,b,c⟩,t⟩
  exact ⟨z,k,b,w,l,c,(v w l y j).mpr t⟩

theorem binary (q : ∀ z ∈ Q, R z z) (p : ∀ z ∈ P, R z z)
    (h : ∀ M ∈ L, M = Q ∨ M = P) : BinaryPath R Q P L := by
  have e : BinaryPath R Q P [] := ⟨0,fun _ _ _ _ => Iff.rfl⟩
  induction L using List.twoStepInduction with
  | nil => exact e
  | singleton m =>
    rcases h m List.mem_cons_self with rfl|rfl
    · exact BinaryPath.home chain q e
    refine ⟨1,fun x _ y i => ?_⟩
    constructor
    · rintro ⟨z,j,a,b⟩
      exact ⟨y,i,⟨z,j,a,b⟩,q y i⟩
    rintro ⟨w,_,⟨z,j,a,b⟩,c⟩
    exact ⟨z,j,a,chain b c⟩
  | cons_cons m n L ih both =>
    have t := both n (fun M i => h M (List.mem_cons_of_mem _ i))
    rcases h m List.mem_cons_self with rfl|rfl
    · exact BinaryPath.home chain q t
    rcases h n (by simp) with rfl|rfl
    · exact (ih (fun M i => h M (by simp [i]))).step
    obtain ⟨k,j⟩ := t
    exact ⟨k,fun x a y b => (repeat_stop (R := R) (P := n) chain p).trans (j x a y b)⟩

end
end Radar.Radiation.Signal
