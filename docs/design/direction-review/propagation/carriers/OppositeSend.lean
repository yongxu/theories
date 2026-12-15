import ThreeMix

/-! Cancel a common return program in a two-way and a
three-way lottery. Additivity belongs to a derived quantity.
No comparison between trial numbers and deadlines is made. -/
namespace Relay.Medium
noncomputable section
open Set Radar Radar.Carrier
open scoped ComplexOrder
variable {G W I O K Q V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → K → Port S} {M : Medium L P}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a : G →+ V} {w f : ℕ → G → ℝ}

variable {p : M.Ticket → ℝ} {k l : ℕ} {x y : G} {s t u : M.Ticket}
    {α β γ : ℝ}

theorem Balanced.join (b : Balanced a p) (r : M.clock.Coordinates a) :
    M.clock.Joins (lifted p) := by
  intro k x l y h i
  let z := -(x+y)
  let n := M.clock.ticks z
  have q := (M.clock.join x y).trans (Nat.add_le_add h i)
  have e := time_nonneg r (x := z) le_rfl
  have m := b (M.pick k x) (M.pick l y) (M.pick n z) _ _ _
    (time_nonneg r h) (time_nonneg r i) e
    (by rw [actual_speed r h,actual_speed r i,actual_speed r le_rfl,
      ← map_add,← map_add];simp [z])
  have u := b.two (s := M.pick (k+l) (x+y)) (t := M.pick n z)
    (time_nonneg r q) e
    (by rw [actual_speed r q,actual_speed r le_rfl,← map_add];simp [z])
  rw [M.clock.exposure_joins r.sync k x l y h i] at u
  unfold lifted
  rw [M.clock.exposure_joins r.sync k x l y h i]
  exact add_right_cancel (u.trans m.symm)

theorem Balanced.count (b : Balanced a p) (r : M.clock.Coordinates a) (d : Chance p) :
    M.clock.Counter M.clock.exposure (lifted p) := by
  refine ⟨b.join r,fun k x i => ?_⟩
  have c := time_nonneg r i
  exact ⟨mul_nonneg c (d _).1,mul_le_of_le_one_right c (d _).2⟩

theorem Ticket.label_speed (s : M.Ticket) (a : G →+ V) :
    M.clock.label a s.k s.endpoint = s.time • ray (s.speed a) := by
  apply Prod.ext
  · simp [Travel.label,ray,Ticket.time]
  exact (s.scales a).symm

theorem Balanced.extend (b : Balanced a p) (r : M.clock.Coordinates a) (d : Chance p) :
    ∃ f : (ℝ × V) → ℝ, Counts f ∧ ∀ s : M.Ticket, f (ray (s.speed a)) = p s := by
  obtain ⟨m,c,h⟩ := (b.count r d).extend (M.clock.exposure_fair r.sync) r
  obtain ⟨F,e⟩ := c.linear
  refine ⟨m,c,fun s => ?_⟩
  have j := h _ _ s.possible
  rw [← e _ (r.label_future s.possible),s.label_speed,map_smul,smul_eq_mul,
    e _ (show Future (ray (s.speed a)) from s.bounded r),lifted,b.observed r s] at j
  exact mul_left_cancel₀ (show s.time ≠ 0 from s.timed.ne') j

end
end Relay.Medium
