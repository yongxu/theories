import Extension
import RoundTrip

/-! A proposed change gives the reading of one raw step and additive
translations on the actual group of sites. It is tested on integer
transmissions. The target may be read operationally via OneCone. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : Travel G) {a : G →+ V} {r : G →+ (ℝ × V)} {u : ℝ × V}

def Passes (u : ℝ × V) (r : G →+ (ℝ × V)) :=
  ∀ (x : G) (k : ℕ), D.ticks x ≤ k → Future (k • u + r x)

theorem boundary_report (pass : D.Passes u r) (x : G) :
    Future (D.rate x • u + r x) := by
  have h := ((D.limit x).smul (tendsto_const_nhds (x := u))).add
    (tendsto_const_nhds (x := r x))
  apply future_closed.mem_of_tendsto h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n pos
  have b := future_scale (pass (n • x) _ le_rfl)
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ n (r x),
    smul_add,inv_smul_smul₀ (Nat.cast_ne_zero.mpr pos.ne' : (n:ℝ) ≠ 0),smul_smul,
    mul_comm,← div_eq_mul_inv] at b
  exact b

def together (sync : D.gauge.Reciprocal) (u : ℝ × V) (r : G →+ (ℝ × V)) :
    G →+ (ℝ × V) where
  toFun x := D.gauge.drift x • u + r x
  map_zero' := by simp [Gauge.drift]
  map_add' x y := by
    rw [D.gauge.reciprocal_iff.mp sync,add_smul,map_add]
    abel

theorem pass_iff (sync : D.gauge.Reciprocal)
    (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = D.gauge.radar.time x) :
    D.Passes u r ↔ ∃ F : Chart V, F.act (1,0) = u ∧
      ∀ x, F.act (0,a x) = D.gauge.drift x • u + r x := by
  constructor
  · intro pass
    have tick : Future u := by simpa using pass 0 1 (by simp [D.idle])
    apply extend_report (b := D.together sync u r) full tick
    intro x
    change Future (‖a x‖ • u + (D.gauge.drift x • u + r x))
    rw [← add_assoc,← add_smul,size,← D.gauge.split]
    exact D.boundary_report pass x
  · rintro ⟨F,tick,w⟩ x k h
    have le : D.gauge.time x ≤ (k:ℝ) :=
      (show D.rate x ≤ (D.ticks x:ℝ) by
        simpa [bill] using D.no_larger x (n := 1) (by decide)).trans (Nat.cast_le.mpr h)
    rw [D.gauge.split,← size] at le
    have ok : Future (((k:ℝ)-D.gauge.drift x) • ((1,0):ℝ × V) + (0,a x)) := by
      simp only [Future,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
        smul_zero,zero_add,smul_eq_mul,mul_one,add_zero]
      linarith
    have b := F.moves _ ok
    rw [map_add,F.linear,tick,w,← add_assoc,← add_smul,sub_add_cancel,
      Nat.cast_smul_eq_nsmul] at b
    exact b

end
end Relay.Travel
