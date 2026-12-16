import Calendar
import ActualSchedule

/-! A common station assignment is used for all clocks and
all three pulses. At every scale a given point of space has
the same address, regardless of the date. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

open Filter Topology Set Radar Radar.Gradiometer Medium
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : G →+ V}
    {g : Radar.Metric V} {e b c : V} {p : g.Basis3 e b c} {s r d : ℝ} {m k : ℕ → ℕ}

structure SitesAt (a : G →+ V) where
  addr : V → ℕ → G
  near : ∀ x, Near a id (addr x) x
  zero : addr 0 = 0

theorem site_table (full : Submodule.span ℝ (range a) = ⊤) : Nonempty (SitesAt a) := by
  classical
  have near (v : V) : ∃ f : ℕ → G, Near a id f v := by
    obtain ⟨C,_,h⟩ := tracks a full v
    choose f r using fun n : ℕ => h n
    refine ⟨f,fun ε e => ?_⟩
    obtain ⟨b,q⟩ := exists_nat_gt (C/ε)
    filter_upwards [eventually_ge_atTop b] with i l
    exact (r i).trans_lt ((div_lt_iff₀ e).mp (q.trans_le (Nat.cast_le.mpr l)))
  choose f t using near
  refine ⟨fun v => if v = 0 then 0 else f v,?_,if_pos rfl⟩
  intro v
  dsimp only
  split
  · subst v
    intro ε e
    filter_upwards [eventually_gt_atTop 0] with i l
    simpa using mul_pos (Nat.cast_pos.mpr l) e
  · exact t v

variable (S : SitesAt a) (B : Calendar s r m k) (h : Function.Surjective D.jump)
  (rate : ∀ x, (D.medium h).clock.rate x = ‖a x‖)
  (all : (D.medium h).AllTargets a)

def SitesAt.whenAt (x : ℝ × V) : Appointment G := ⟨S.addr x.2,B.date x.1⟩

include rate in
theorem SitesAt.placed (x : ℝ × V) :
    (D.medium h).Placed a id (S.whenAt B x) x := by
  have drift (y : G) : (D.medium h).clock.gauge.drift y = 0 := by
    change ((D.medium h).clock.rate y - (D.medium h).clock.rate (-y)) / 2 = 0
    simp [rate]
  refine ⟨S.near x.2,fun ε e => ?_⟩
  filter_upwards [B.fits x.1 _ e] with i j
  rw [stamp,drift,sub_zero]
  exact j

def SitesAt.encode (rate : ∀ x, (D.medium h).clock.rate x = ‖a x‖)
    (all : (D.medium h).AllTargets a) : Representation (D.medium h) a id where
  atEvent := S.whenAt B
  placed := S.placed B h rate
  signal x y := (S.placed B h rate x).signal (S.placed B h rate y)
    (Travel.faithful a (D.medium h).clock rate).1 all tendsto_id

end
end Relay.TrackPlan
