import RayPaths

/-! Calculate the action from direction readings alone. A common
positive change in the scale cancels. Agreement on transverse
unit inputs already determines the entire action. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

local notation "W" => ℝ × V
variable {z w : ℝ × V} (ee : g.dot e e = 1)

def side (e x : V) := Beside e (0,x)

def observed (e : V) (F : (ℝ × V) →+ (ℝ × V)) (x : V) :=
  unit (screen e (F (0,x)))

def ExtendsReadings (e : V) (F : (ℝ × V) →+ (ℝ × V)) (P : End V) :=
  P e = e ∧ ∀ x, side e x → ‖x‖ = 1 → P x = observed e F x

include ee

theorem side_iff (x : V) : side e x ↔ g.dot e x = 0 := by
  simp [side,beside_iff ee,tensor_apply]

theorem ends_agree (a : P e = e) (b : Q e = e)
    (p : ∀ x, side e x → ‖x‖ = 1 → P x = Q x) : P = Q := by
  have each (x : V) (h : g.dot e x = 0) : P x = Q x := by
    by_cases n : x = 0
    · simp [n]
    have l : ‖unit x‖ = 1 := by
      rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr n)]
    have z := p (unit x) ((side_iff ee _).mpr (g.unit_right h)) l
    conv => lhs; rw [← recover x,map_smul,z,← map_smul,recover]
  ext x
  have eq := each _ (foot_perp ee x)
  rw [foot_apply,map_sub,map_sub,map_smul,map_smul,a,b] at eq
  exact sub_left_inj.mp eq

variable {F : Chart V} (h : F.Reflects) (k : Keeps F e)
include h k

theorem unit_seen : ExtendsReadings e F.act (g.induced F e) := by
  refine ⟨induced_axis ee F,fun x p l => ?_⟩
  have t := (side_iff ee x).mp p
  have u : g.dot (g.induced F e x) (g.induced F e x) = 1 := by
    rw [induced_iso ee h k,g.square,l,one_pow]
  have scale : screen e (F.act (0,x)) = g.stretch F • g.induced F e x := by
    rw [induced_side F t,viewed_apply,smul_inv_smul₀ (g.stretch_pos h).ne']
  have pos := g.stretch_pos h
  have w : ‖g.induced F e x‖ = 1 := by
    rw [g.square] at u
    nlinarith [norm_nonneg (g.induced F e x)]
  rw [observed,scale,unit,norm_smul,Real.norm_eq_abs,abs_of_pos pos,w,mul_one,
    inv_smul_smul₀ pos.ne']

theorem exact_screen : ∃! P, ExtendsReadings e F.act P := by
  have s := unit_seen ee h k
  exact ⟨_,s,fun P r => ends_agree ee r.1 s.1
    (fun x a b => (r.2 x a b).trans (s.2 x a b).symm)⟩

end
end Radar.Metric
