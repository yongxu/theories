import WeightVector
import ConeToQubit

/-! Every admissible count on this cone is the Born
pairing with a unique effect. Conversely every effect defines
an admissible count. The construction makes no statement that
every mathematically admissible detector can be built. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

open Relay
local notation "W" => (ℝ × V)
variable {u v : V} {f : (ℝ × V) → ℝ} {x y : ℝ × V}

open Spin
open scoped ComplexOrder
variable {e a b : V}

def Effect (A : Op) := A.PosSemidef ∧ (1-A).PosSemidef

def Born (F : W →ₗ[ℝ] Op) (f : W → ℝ) (A : Op) :=
  Effect A ∧ ∀ x, Future x → (A*F x).trace = (f x : ℂ)

omit [NormedSpace ℝ V] in
theorem counts_of_eq {f' : W → ℝ} (c : Counts f') (r : ∀ z, Future z → f z = f' z) :
    Counts f := by
  refine ⟨fun z i => by rw [r z i];exact c.bounds _ i,fun z w i j => ?_⟩
  rw [r _ (future_sum i j),r _ i,r _ j,c.together _ _ i j]

theorem top_matrix (g : Metric V) (e a b : V) :
    asMatrix g e a b (topLabel V) = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [block,topLabel,Spin.matrix]

variable (h : g.Basis3 e a b)
include h

theorem product (x y : W) :
    (asMatrix g e a b x * asMatrix g e a b y).trace = (joint g x y : ℂ) := by
  rw [block,block,pairing,joint,coordinates h x.2 y.2]
  congr 1
  ring

theorem born_iff {z : W} : Born (asMatrix g e a b) f (asMatrix g e a b z) ↔ Gives g f z := by
  unfold Born Effect Gives
  rw [← top_matrix g e a b,← map_sub,future h,future h]
  have l (x : W) :
      (asMatrix g e a b z * asMatrix g e a b x).trace = (f x : ℂ) ↔ f x = joint g z x := by
    rw [product h,Complex.ofReal_inj,eq_comm]
  simp only [l,and_assoc]

theorem Counts.rule (c : Counts f) : ∃! A, Born (asMatrix g e a b) f A := by
  obtain ⟨x,p,d⟩ := c.dual (show g.Three from ⟨e,a,b,h⟩)
  refine ⟨_,(born_iff h).mpr p,fun A w => ?_⟩
  obtain ⟨y,rfl⟩ := (represents h A).mp w.1.1.isHermitian
  rw [d y ((born_iff h).mp w)]

theorem Born.counts {A : Op} (p : Born (asMatrix g e a b) f A) : Counts f := by
  obtain ⟨y,rfl⟩ := (represents h A).mp p.1.1.isHermitian
  obtain ⟨i,j,r⟩ := (born_iff h).mp p
  exact counts_of_eq ((joint_counts _ _).mpr ⟨i,j⟩) r

theorem realizes {A : Op} (p : Effect A) :
    ∃ f, Counts f ∧ Born (asMatrix g e a b) f A := by
  obtain ⟨y,rfl⟩ := (represents h A).mp p.1.isHermitian
  have c : Born (asMatrix g e a b) (joint g y) (asMatrix g e a b y) :=
    ⟨p,fun z _ => product h y z⟩
  exact ⟨_,Born.counts h c,c⟩

end
end Radar.Carrier
