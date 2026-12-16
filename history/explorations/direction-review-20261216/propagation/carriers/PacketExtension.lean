import ActualLabels

/-! An operation on finite transmissions that respects
concatenation and observable reachability extends uniquely.
The extension is inferred from integer tests. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar Radar.Carrier
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Travel G} {a : G →+ V} {x y : G} {k l : ℕ}

local notation "W" => (ℝ × V)

structure PacketMap (D : Travel G) (b : ℕ → G → (ℝ × V)) : Prop where
  serial : D.Joins b
  sends : ∀ k x, D.ticks x ≤ k → Future (b k x)

variable {b : ℕ → G → (ℝ × V)}

theorem PacketMap.extend (p : D.PacketMap b) (r : D.Coordinates a) :
    ∃! F : W →ₗ[ℝ] W, (∀ z, Future z → Future (F z)) ∧
      ∀ k x, D.ticks x ≤ k → F (D.label a k x) = b k x := by
  have t : D.Passes (b 1 0) p.serial.offset := by
    intro x k i
    rw [← p.serial.formula i]
    exact p.sends k x i
  obtain ⟨A,e,h⟩ := (D.pass_iff r.sync r.full r.size).mp t
  let F : W →ₗ[ℝ] W := A.act.toRealLinearMap A.continuous |>.toLinearMap
  have c (k : ℕ) (x : G) (i : D.ticks x ≤ k) : F (D.label a k x) = b k x := by
    change A.act _ = _
    rw [label_decomp,map_add,A.linear,e,h,← add_assoc,← add_smul,exposure,sub_add_cancel,
      Nat.cast_smul_eq_nsmul,← p.serial.formula i]
  exact ⟨F,⟨A.moves,c⟩,fun H z =>
    r.determine fun k x i => (z.2 k x i).trans (c k x i).symm⟩

theorem Joins.nonnegative {f : ℕ → G → ℝ} (h : D.Joins f)
    (pos : ∀ k x, D.ticks x ≤ k → 0 ≤ f k x) (r : D.Coordinates a) :
    ∃ F : W →ₗ[ℝ] ℝ, (∀ z, Future z → 0 ≤ F z) ∧
      ∀ k x, D.ticks x ≤ k → F (D.label a k x) = f k x := by
  have p : D.PacketMap (fun k x => (f k x,(0:V))) := by
    constructor
    · intro k x l y u v
      exact Prod.ext (h k x l y u v) (add_zero (0:V)).symm
    intro k x i
    simpa [Future] using pos k x i
  obtain ⟨A,⟨q,w⟩,_⟩ := p.extend r
  refine ⟨(LinearMap.fst ℝ ℝ V).comp A,fun z i => ?_,fun k x i => ?_⟩
  · exact (norm_nonneg _).trans (q z i)
  exact congrArg Prod.fst (w k x i)

end
end Relay.Travel
