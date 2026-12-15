import MatchingChart
import LocalRecord

/-! Two readings, modulo local changes of description. The
initial events, observers and coordinate domains need not have
been matched. The field can also be carried by the identification. -/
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

theorem two_local (left : Illuminated A p j) (right : Illuminated H p j)
    (gravity : 0 < j) (r : Session c T) (s : Session q T) :
    Match c q 0 ∧ Match c q T ↔ Nonempty (NearMap g A H x y v w) := by
  rw [endpoints left right gravity r s]
  constructor
  · intro same
    obtain ⟨m,_⟩ := local_description left right gravity.ne' r s same
    exact ⟨m⟩
  rintro ⟨m⟩
  exact near_same left right gravity r m

theorem paired_field {K : Horizon.Constants} (left : Balanced A p K) (right : Balanced H p K)
    (r : Session c T) (s : Session q T) :
    Match c q 0 ∧ Match c q T ↔ ∃ m : NearMap g A H x y v w, m.carries e a := by
  have l := (balance_iff A p K).mp left
  have h := (balance_iff H p K).mp right
  have i := half_pos K.positive
  refine ⟨fun f => local_description l h i.ne' r s ((endpoints l h i r s).mp f),?_⟩
  rintro ⟨m,_⟩
  exact (two_local l h i r s).mpr ⟨m⟩

end
end Radar.Radiation
