import TrialPrep

/-! Draw one program out of at most three. Only compare
lotteries whose mean observed velocity is zero. Nonnegative
weights can be divided by their sum whenever it is nonzero. -/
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

def Chance (p : M.Ticket → ℝ) := ∀ s, 0 ≤ p s ∧ p s ≤ 1

def Balanced (a : G →+ V) (p : M.Ticket → ℝ) :=
  ∀ (s t u : M.Ticket) (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ →
    α • s.speed a + β • t.speed a + γ • u.speed a = 0 →
    α*p s + β*p t + γ*p u = (α+β+γ)*p (M.pick 1 0)

def lifted (p : M.Ticket → ℝ) (k : ℕ) (x : G) :=
  M.clock.exposure k x * p (M.pick k x)

theorem Balanced.two (h : Balanced a p) (e : 0 ≤ α) (b : 0 ≤ β)
    (z : α • s.speed a + β • t.speed a = 0) :
    α*p s + β*p t = (α+β)*p (M.pick 1 0) := by
  simpa using h s t t α β 0 e b le_rfl (by rw [z,zero_smul,add_zero])

theorem time_nonneg (r : M.clock.Coordinates a) (h : M.clock.ticks x ≤ k) :
    0 ≤ M.clock.exposure k x :=
  (norm_nonneg (a x)).trans (r.label_future h)

theorem actual_speed (r : M.clock.Coordinates a) (h : M.clock.ticks x ≤ k) :
    M.clock.exposure k x • (M.pick k x).speed a = a x := by
  rcases (time_nonneg r h).eq_or_lt with z|q
  · have e : ‖a x‖ ≤ M.clock.exposure k x := r.label_future h
    rw [← z,zero_smul,(norm_le_zero_iff.mp (e.trans z.ge))]
  have b := pick_at h q
  have v : (M.pick k x).time = M.clock.exposure k x := by rw [Ticket.time,b.1,b.2]
  rw [← v,Ticket.scales,b.2]

theorem Balanced.observed (b : Balanced a p) (r : M.clock.Coordinates a) (s : M.Ticket) :
    p (M.pick s.k s.endpoint) = p s := by
  let x := s.endpoint
  let t := M.clock.ticks (-x)
  have y := time_nonneg r (x := -x) le_rfl
  have e : M.clock.exposure t (-x) • (M.pick t (-x)).speed a = -a s.endpoint := by
    rw [actual_speed r le_rfl,map_neg]
  have d := b.two (s := s) (t := M.pick t (-x)) s.timed.le y
    (by rw [e];change s.time • s.speed a + _ = _;rw [Ticket.scales,add_neg_cancel])
  have f := b.two (s := M.pick s.k s.endpoint) (t := M.pick t (-x)) s.timed.le y
    (by rw [e,actual_speed r s.possible,add_neg_cancel])
  exact mul_left_cancel₀ s.timed.ne' (add_right_cancel (f.trans d.symm))

end
end Relay.Medium
