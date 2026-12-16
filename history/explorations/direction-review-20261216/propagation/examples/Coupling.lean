import ExactPair
import InteriorValue

/-! If the coupling is also unknown, one interior reading
suffices. Its direction of change is fixed in advance, conditional
on the two endpoint readings being the same. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable {y v w : ℝ × V} {c : A.frame.FreeFall p x v} {q : H.frame.FreeFall p y w} {T : ℝ}

variable {d t : ℝ}

theorem lower_between (left : Illuminated A p j) (right : Illuminated H p d)
    (gravity : 0 < j) (larger : j < d) (r : Session c T) (s : Session q T)
    (first : Match c q 0) (last : Match c q T) (h : t ∈ Ioo 0 T) :
    signal q t < signal c t := by
  have dz := (gravity.trans larger).ne'
  have m := r.sample left gravity.ne'
  have n := s.sample right dz
  have g := (r.compare s).mp first
  rw [← g] at n
  have e := (r.equal_ratio s left right gravity.ne' dz first T
    (right_mem_Icc.mpr r.duration.le)).mp last
  have l := three_times h r.light m n gravity.le larger (r.one.trans s.one.symm) e
  have i := Ioo_subset_Icc_self h
  rw [r.reading left gravity.ne' t i,s.reading right dz t i,← g]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ l (n.positive t i).le (by decide : 6 ≠ 0))
    (pow_pos r.light 2)

theorem three_local (left : Illuminated A p j) (right : Illuminated H p d)
    (gravity : 0 < j) (other : 0 < d) (r : Session c T) (s : Session q T)
    (h : t ∈ Ioo 0 T) :
    Match c q 0 ∧ Match c q t ∧ Match c q T ↔
      j = d ∧ ∃ m : NearMap g A H x y v w, m.carries e a := by
  constructor
  · rintro ⟨a,b,l⟩
    have eq : j = d := by
      rcases lt_trichotomy j d with z|z|z
      · exact False.elim ((lower_between left right gravity z r s a l h).ne (Eq.symm b))
      · exact z
      exact False.elim ((lower_between right left other z s r (Eq.symm a) (Eq.symm l) h).ne b)
    subst d
    exact ⟨rfl,local_description left right gravity.ne' r s
      ((endpoints left right gravity r s).mp ⟨a,l⟩)⟩
  rintro ⟨rfl,m,_⟩
  have z := records left right gravity r s (near_same left right gravity r m)
  exact ⟨z 0 (left_mem_Icc.mpr r.duration.le),z t (Ioo_subset_Icc_self h),
    z T (right_mem_Icc.mpr r.duration.le)⟩

end
end Radar.Radiation
