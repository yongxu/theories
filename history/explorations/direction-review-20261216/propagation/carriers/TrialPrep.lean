import FiniteBorn

/-! One trial selects one actual implementation of a delivery.
Even programs with identical endpoints and deadlines may have
different outputs. The sampling weight is independent of its duration. -/
namespace Relay.Medium
noncomputable section
open Set Radar Radar.Carrier
open scoped ComplexOrder
variable {G W I O K Q V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → K → Port S} {M : Medium L P}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a : G →+ V} {w f : ℕ → G → ℝ}

structure Ticket (M : Medium L P) where
  k : ℕ
  endpoint : G
  program : W → W
  run : Run L k program
  carries : Sends program (P 0 M.ref) (P endpoint M.ref)
  timed : 0 < M.clock.exposure k endpoint

theorem Ticket.possible (s : M.Ticket) : M.clock.ticks s.endpoint ≤ s.k :=
  (M.delivered_iff _ _).mp ⟨s.program,s.run,s.carries⟩

def Ticket.time (s : M.Ticket) := M.clock.exposure s.k s.endpoint

def Ticket.speed (s : M.Ticket) (a : G →+ V) := s.time⁻¹ • a s.endpoint

theorem Ticket.scales (s : M.Ticket) (a : G →+ V) :
    s.time • s.speed a = a s.endpoint :=
  smul_inv_smul₀ (show s.time ≠ 0 from s.timed.ne') _

theorem Ticket.bounded (s : M.Ticket) (r : M.clock.Coordinates a) : ‖s.speed a‖ ≤ 1 := by
  have u : ‖a s.endpoint‖ ≤ s.time := r.label_future s.possible
  rw [speed,time,norm_smul_of_nonneg (inv_nonneg.mpr s.timed.le),inv_mul_le_iff₀ s.timed,mul_one]
  exact u

variable (M)

theorem unit_time : M.clock.exposure 1 0 = 1 := by simp [Travel.exposure,Gauge.drift]

theorem ticket (k : ℕ) (x : G) (s : M.clock.ticks x ≤ k) (t : 0 < M.clock.exposure k x) :
    ∃ u : M.Ticket, u.k = k ∧ u.endpoint = x := by
  obtain ⟨f,h,e⟩ := (M.delivered_iff k x).mpr s
  exact ⟨⟨k,x,f,h,e,t⟩,rfl,rfl⟩

def idleTicket : M.Ticket :=
  (M.ticket 1 0 (by simp [M.clock.idle]) (by rw [M.unit_time];exact one_pos)).choose

def pick (k : ℕ) (x : G) : M.Ticket := by
  classical
  exact if b : M.clock.ticks x ≤ k ∧ 0 < M.clock.exposure k x then
    (M.ticket k x b.1 b.2).choose else M.idleTicket

variable {M} {k : ℕ} {x : G}

theorem pick_at (h : M.clock.ticks x ≤ k) (t : 0 < M.clock.exposure k x) :
    (M.pick k x).k = k ∧ (M.pick k x).endpoint = x := by
  rw [pick,dif_pos (And.intro h t)]
  exact (M.ticket k x h t).choose_spec

theorem first_ticket (M : Medium L P) (a : G →+ V) :
    (M.pick 1 0).speed a = 0 := by
  have e := pick_at (M := M) (k := 1) (x := 0) (by simp [M.clock.idle])
    (by rw [M.unit_time];exact one_pos)
  rw [Ticket.speed,e.2,map_zero,smul_zero]

end
end Relay.Medium
