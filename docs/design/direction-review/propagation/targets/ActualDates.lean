import SitesAt

/-! Read the actual addresses and signed integer dates. The
two clocks display different proper labels from these dates.
There is one table and only one physical station for the center. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

open Filter Topology Set Radar Radar.Gradiometer Medium
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : G →+ V}
    {g : Radar.Metric V} {e b c : V} {p : g.Basis3 e b c} {s r d : ℝ} {m k : ℕ → ℕ}

open Real

theorem two_lengths (i : d ∈ Ioo (0:ℝ) 1) :
    sin d < Radar.Gradiometer.radius d ∧ Radar.Gradiometer.radius d < 2*sin d := by
  have b := cos_pos_of_mem_Ioo (fits i)
  have l : cos d < 1 := by
    have c := sin_sq_add_cos_sq d
    nlinarith [sq_pos_of_pos (sine i)]
  have z : 0 < 1 + cos d := by linarith
  rw [Radar.Gradiometer.radius,lt_div_iff₀ z,div_lt_iff₀ z]
  constructor <;> nlinarith [sine i]

/-- The two lists of visits agree exactly at every integer scale,
including the launches at the center and mirror with raw date zero. -/
def Marks (C R : Stations G) (d : ℝ) (X Y : ℕ → G) (m k : ℕ → ℕ) :=
  let A := fun i => (m i : ℤ)
  let B := fun i => (k i : ℤ)
  let T := fun i => ((2*m i : ℕ) : ℤ)
  C.visit (-arrival d) = ⟨0,-T⟩ ∧ R.visit (-d) = ⟨X,-A⟩ ∧
  C.visit 0 = ⟨0,0⟩ ∧ C.visit (-d) = ⟨0,-B⟩ ∧ R.visit 0 = ⟨Y,0⟩ ∧
  C.visit d = ⟨0,B⟩ ∧ R.visit d = ⟨X,A⟩ ∧ C.visit (arrival d) = ⟨0,T⟩

variable (S : SitesAt a) (B : Calendar (sin d) (Radar.Gradiometer.radius d) m k)
    (h : Function.Surjective D.jump) (rate : ∀ x, (D.medium h).clock.rate x = ‖a x‖)
    (all : (D.medium h).AllTargets a) (p : g.Basis3 e b c)

theorem SitesAt.marks (i : d ∈ Ioo (0:ℝ) 1) :
    let U := S.encode B h rate all
    Marks (U.row (falling p 0)) (U.row (falling p (mirror d))) d
      (S.addr (sin d • e)) (S.addr (Radar.Gradiometer.radius d • e)) m k := by
  have u : X (-d) (mirror d) = -sin d := by
    rw [← (Radar.Gradiometer.meets i).1]
    simp [X,den,neg_div]
  have v : Y (-d) (mirror d) = sin d := by
    rw [← (Radar.Gradiometer.meets i).2]
    simp [Y,den]
  have send0 : X (-arrival d) 0 = -(2*sin d) := by rw [send,← central,receive]
  have y (t : ℝ) : Y t 0 = 0 := by simp [Y]
  have x (r : ℝ) : X 0 r = 0 := by simp [X]
  have l := sine i
  have z := l.trans (two_lengths i).1
  simp only [Marks,Representation.row,SitesAt.encode,falling,whenAt,event,
    send0,u,v,y,x,send d,central d,mirror_Y i,(Radar.Gradiometer.meets i).1,(Radar.Gradiometer.meets i).2,receive,
    zero_smul,S.zero,B.negative _ l,B.negative _ z,B.negative _ (mul_pos zero_lt_two l),
    B.short,B.double,B.long,B.zero,and_self]

end
end Relay.TrackPlan
